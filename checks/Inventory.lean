import Solution

/- Print a manifest for comparison with a second kernel implementation. -/
open Lean Elab Command in
run_cmd do
  let hdr := (← getEnv).header
  for m in hdr.moduleNames, md in hdr.moduleData do
    if (`Solution).isPrefixOf m then
      for ci in md.constants do
        if ci.isTheorem && (ci.isUnsafe || ci.isPartial) then throwError "Non-total theorem {ci.name}"
        let kind := if ci.isUnsafe || ci.isPartial then "compiler" else match ci with
          | .thmInfo .. => "thmDecl"
          | .defnInfo .. => "defnDecl"
          | .inductInfo .. => "inductDecl"
          | .ctorInfo .. => "constructor"
          | .recInfo .. => "recursor"
          | _ => "other"
        IO.println s!"{m}\t{kind}\t{ci.name}"
