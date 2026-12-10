/-
Copyright (c) 2026 iamtrulygod. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: iamtrulygod
-/
import SMachineEmulation.SMachine.Hardware
import SMachineEmulation.SMachine.Rule
import SMachineEmulation.SMachine.Defs
import SMachineEmulation.SMachine.Basic
import SMachineEmulation.SMachine.OneSector
import SMachineEmulation.SMachine.Bases
import SMachineEmulation.SMachine.Time
import SMachineEmulation.SMachine.Group
import SMachineEmulation.SMachine.TwoSided
import SMachineEmulation.SMachine.Turn
import SMachineEmulation.SMachine.Spell
import SMachineEmulation.SMachine.Normalize
import SMachineEmulation.SMachine.CyclicPerm
import SMachineEmulation.SMachine.Primitive
import SMachineEmulation.SMachine.PrimitiveStd
import SMachineEmulation.SMachine.PrimitiveLR
import SMachineEmulation.SMachine.PrimitiveTurn
import SMachineEmulation.SGraph.SMachine
import SMachineEmulation.SGraph.Complexity
import SMachineEmulation.SGraph.Defs
import SMachineEmulation.SGraph.Fragment
import SMachineEmulation.SGraph.Correspondence
import SMachineEmulation.SGraph.Correspondence2
import SMachineEmulation.TM.Defs
import SMachineEmulation.TM.Theorem11
import SMachineEmulation.Relation.Basic
import SMachineEmulation.SGraph.Operation
import SMachineEmulation.SGraph.Copy
import SMachineEmulation.SGraph.Counter
import SMachineEmulation.SGraph.SStar
import SMachineEmulation.SGraph.SStarDeg0
import SMachineEmulation.SGraph.SStarComp
import SMachineEmulation.SGraph.Example66
import SMachineEmulation.SGraph.SStarTransport
import SMachineEmulation.SGraph.Example719
import SMachineEmulation.SGraph.Expansion
import SMachineEmulation.SGraph.Theorem810
import SMachineEmulation.SGraph.Theorem810Counter
import SMachineEmulation.SGraph.Example88
import SMachineEmulation.SGraph.ObjComplexity

/-!
# Quasilinear Emulation of Turing Machines by S-machines

Unofficial Lean 4 formalization of Bogdan Chornomaz and Francis Wagner, *Quasilinear Emulation of Turing Machines by S-machines*, arXiv:2304.07603.
Modules are added here as they are written; see `README.md` for the plan.
-/
