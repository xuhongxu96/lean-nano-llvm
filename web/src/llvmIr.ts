import type * as Monaco from 'monaco-editor'

export const LLVM_IR = 'llvm-ir'

export function registerLlvmIr(monaco: Pick<typeof Monaco, 'languages'>) {
  monaco.languages.register({ id: LLVM_IR })
  monaco.languages.setMonarchTokensProvider(LLVM_IR, {
    tokenizer: {
      root: [
        [/;.*/, 'comment'],
        [/[@%]("(?:[^"\\]|\\.)*"|[-a-zA-Z0-9_.$]+)/, 'variable'],
        [/"(?:[^"\\]|\\.)*"/, 'string'],
        [/\b(i\d+|half|float|double|fp128|ptr|void|label|metadata)\b/, 'type'],
        [/\b(define|declare|target|datalayout|global|constant|attributes|ret|br|switch|unreachable)\b/, 'keyword'],
        [/\b(add|sub|mul|and|or|xor|sdiv|udiv|srem|urem|shl|lshr|ashr|icmp|fcmp|select|phi|call|alloca|load|store|getelementptr|freeze|trunc|zext|sext|bitcast|ptrtoint|inttoptr)\b/, 'keyword'],
        [/\b(nsw|nuw|exact|inbounds|noundef|nonnull|poison|undef|zeroinitializer|true|false|null)\b/, 'constant'],
        [/-?(0x[0-9a-fA-F]+|\d+(\.\d+)?)/, 'number'],
      ],
    },
  })
}
