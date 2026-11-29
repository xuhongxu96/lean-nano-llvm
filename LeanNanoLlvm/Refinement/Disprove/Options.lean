import Lean

/-! # Options of `llvm_disprove` -/

register_option llvm_disprove.leaveGoals : Bool := {
  defValue := false
  descr := "llvm_disprove: when every other certificate fails and the source takes value choices, \
    leave the statements about bit vectors in the choice variables that the source's symbolic \
    execution (`Config.Avoids`) ends with, for a decision procedure such as `bv_decide`, instead \
    of failing"
}
