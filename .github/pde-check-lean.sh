#!/usr/bin/env bash
# 机械检查一个 Lean 项目：构建、禁用写法、每个声明依赖的公理。
#   check-lean.sh <lean 项目目录> [报告输出文件]
# 运行在 GitHub Actions 上（本机内存不够编译 Mathlib）：
#   - 研究仓库的 .github/workflows/lean.yml 每次推送都跑一遍（研究助手自检）
#   - 审查者自己的验证仓库在干净环境里再跑一遍（独立检验）
# 可选环境变量：
#   EXTRA_CLAIMS  额外要检查公理的完整声明名（空格分隔），审查者补充用
#   EXTRA_FILE    项目目录内的一个额外 .lean 文件，构建后单独编译（审查者写的 example / 反例）
# 退出码：0 全部通过；1 构建失败；2 构建通过但有禁用写法、非标准公理或声明未找到。
# 这个脚本只做机械检查，“Lean 陈述是否忠实于论文”必须逐条人工（助手）判断。
set -uo pipefail
DIR=${1:?lean 项目目录}; OUT=${2:-/dev/stdout}
cd "$DIR" || exit 2
rc=0
{
echo "## check-lean $(date -u '+%F %T UTC') @ $(git rev-parse --short=12 HEAD 2>/dev/null || echo no-git)"
echo "toolchain: $(cat lean-toolchain 2>/dev/null)"
echo "mathlib: $(grep -E '^\s*rev\s*=' lakefile.toml 2>/dev/null | head -1)"

echo; echo "### 1. 构建"
mkdir -p .lake
if [[ ! -d .lake/packages/mathlib/.lake/build ]]; then
  timeout 30m lake exe cache get > .lake/pde-cache.log 2>&1 || { echo "WARN: cache get 失败"; tail -20 .lake/pde-cache.log; }
fi
if timeout 80m lake build > .lake/pde-build.log 2>&1; then
  echo "BUILD: PASS"
else
  rc=1
  echo "BUILD: FAIL"
  echo '```'
  grep -nE "error" -A4 .lake/pde-build.log | head -200
  echo "--- 构建日志最后 30 行 ---"; tail -30 .lake/pde-build.log
  echo '```'
fi
sorry_lines=$(grep -E "declaration uses 'sorry'" .lake/pde-build.log || true)
[[ -n $sorry_lines ]] && { echo "构建中使用 sorry 的声明："; echo "$sorry_lines" | sed 's/^/  /' | head -50; }

echo; echo "### 2. 禁用写法（.lake 之外的所有 .lean 文件）"
PAT='\bsorry\b|\badmit\b|^[[:space:]]*(private[[:space:]]+)?axiom[[:space:]]|native_decide|implemented_by|@\[extern|\bunsafe\b|maxHeartbeats[[:space:]]+0|debug\.skipKernelTC|Lean\.Elab|elab[[:space:]]+"|macro_rules|run_cmd|#exit'
hits=$(grep -rnE --include='*.lean' --exclude-dir=.lake --exclude='.pde_reviewer_extra.lean' "$PAT" . || true)
if [[ -z $hits ]]; then echo "FORBIDDEN: none"; else
  echo "FORBIDDEN:（WIP/ 目录内的 sorry 可接受，但对应结论只能算 partial）"; echo "$hits" | sed 's/^/  /'
  echo "$hits" | grep -v '^\./WIP/' | grep -q . && (( rc == 0 )) && rc=2
fi

echo; echo "### 3. 公理依赖"
if [[ -f claims.txt ]] && (( rc != 1 )); then
  root=$(sed -n 's/^# root: *//p' claims.txt | head -1)
  names=$(grep -vE '^\s*(#|$)' claims.txt | awk '{print $2}')
  for n in ${EXTRA_CLAIMS:-}; do names+=$'\n'"$n"; done
  chk=.lake/pde_axiom_check.lean
  { echo "import $root"; echo "$names" | grep -v '^$' | sort -u | sed 's/^/#print axioms /'; } > "$chk"
  out=$(timeout 20m lake env lean "$chk" 2>&1 || true)
  echo '```'; echo "$out"; echo '```'
  bad=$(echo "$out" | grep -oE "depends on axioms: \[[^]]*\]" | sed 's/.*\[//; s/\]//' | tr ',' '\n' \
        | sed 's/ //g' | grep -vE '^(propext|Classical\.choice|Quot\.sound)$' | grep -v '^$' | sort -u || true)
  if [[ -z $bad ]]; then echo "AXIOMS: standard only"; else echo "AXIOMS: NONSTANDARD -> $(echo $bad)"; (( rc == 0 )) && rc=2; fi
  n_claims=$(echo "$names" | grep -v '^$' | sort -u | wc -l)
  n_ok=$(echo "$out" | grep -cE "depends on axioms|does not depend on any axioms" || true)
  echo "claims listed: $n_claims, resolved: $n_ok"
  (( n_ok < n_claims && rc == 0 )) && rc=2
elif (( rc == 1 )); then echo "（构建失败，跳过）"
else echo "WARN: 没有 claims.txt"; (( rc == 0 )) && rc=2
fi

if [[ -n ${EXTRA_FILE:-} && -f ${EXTRA_FILE} ]] && (( rc != 1 )); then
  echo; echo "### 4. 审查者追加文件 $EXTRA_FILE"
  echo '```'; timeout 20m lake env lean "$EXTRA_FILE" 2>&1 | head -150; echo "exit=${PIPESTATUS[0]}"; echo '```'
fi
echo; echo "RESULT: rc=$rc（0 通过 / 1 构建失败 / 2 有禁用写法、非标准公理或声明未找到）"
} > "$OUT" 2>&1
exit $rc
