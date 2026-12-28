import AdS5CFT4.Gauge.NonAbelianWilsonTransport

/-! Actual differentiation of the non-Abelian ordered radial
transport under a smooth smear J of the canonical electric flux:
A→A+εJ. The previous genuine factorial-majorized Dyson jet supplies
existence/parameter differentiability; the inhomogeneous response
ODE is not assumed. The next leaf integrates it to Duhamel's actual
line insertion. -/
noncomputable section
namespace AdS5CFT4.Gauge.NonAbelianWilson
open Set Filter
open AdS5CFT4.Perturbative.StringLax.Ordered
open scoped Topology
variable {A:Type*}[NormedRing A][NormedAlgebra ℝ A][CompleteSpace A]

def shifted (B J:ℝ→A)(ε:ℝ):ℝ→A:=fun s=>B s+ε • J s
def BL (B J:ℝ→A):Family A:=fun ε s=>left (shifted B J ε) s
def DL (J:ℝ→A):Family A:=fun _ s=>left J s
def BR (B J:ℝ→A):Family A:=fun ε s=>rightMinus (shifted B J ε) s
def DR (J:ℝ→A):Family A:=fun _ s=>rightMinus J s
def WU (B J:ℝ→A)(ε s:ℝ):A:=(liftT (BL B J) (DL J) 1 ε s).2
def WV (B J:ℝ→A)(ε s:ℝ):A:=(liftT (BR B J) (DR J) 1 ε s).2

theorem shifted_cont {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J)(ε:ℝ):Continuous (shifted B J ε):=
  CB.add (CJ.const_smul ε)

theorem shifted_joint {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J):
    Continuous (Function.uncurry (shifted B J)):=
  (CB.comp continuous_snd).add (continuous_fst.smul (CJ.comp continuous_snd))

theorem shifted_parameter (B J:ℝ→A)(ε s:ℝ):HasDerivAt (fun ε=>shifted B J ε s) (J s) ε:=by
  unfold shifted
  simpa using ((hasDerivAt_id' ε).smul_const (J s)).const_add (B s)

theorem left_data {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J):
    Continuous (BL B J).uncurry ∧ Continuous (DL J).uncurry ∧
      ∀ε s,HasDerivAt (fun ε=>BL B J ε s) (DL J ε s) ε:=by
  refine ⟨leftMap.continuous.comp (shifted_joint CB CJ),leftMap.continuous.comp (CJ.comp continuous_snd),?_⟩
  intro ε s
  exact leftMap.hasFDerivAt.comp_hasDerivAt ε (shifted_parameter B J ε s)

theorem right_data {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J):
    Continuous (BR B J).uncurry ∧ Continuous (DR J).uncurry ∧
      ∀ε s,HasDerivAt (fun ε=>BR B J ε s) (DR J ε s) ε:=by
  refine ⟨(rightMap.continuous.comp (shifted_joint CB CJ)).neg,
    (rightMap.continuous.comp (CJ.comp continuous_snd)).neg,?_⟩
  intro ε s
  exact (rightMap.hasFDerivAt.comp_hasDerivAt ε (shifted_parameter B J ε s)).neg

theorem actual_U_parameter {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J){s:ℝ}(hs:0≤s)(ε:ℝ):
    HasDerivAt (fun ε=>U (shifted B J ε) s) (WU B J ε s) ε:=
  (both (left_data CB CJ).1 (left_data CB CJ).2.1 (left_data CB CJ).2.2 1 ε hs).2

theorem actual_V_parameter {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J){s:ℝ}(hs:0≤s)(ε:ℝ):
    HasDerivAt (fun ε=>V (shifted B J ε) s) (WV B J ε s) ε:=
  (both (right_data CB CJ).1 (right_data CB CJ).2.1 (right_data CB CJ).2.2 1 ε hs).2

theorem response_initial (B J:ℝ→A)(ε:ℝ):WU B J ε 0=0∧WV B J ε 0=0:=by
  unfold WU WV liftT
  rw [at_zero,at_zero]
  exact ⟨rfl,rfl⟩

theorem actual_U_response {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J){R:ℝ}(hR:0≤R)
    {s:ℝ}(hs:s∈Icc 0 R)(ε:ℝ):
    HasDerivWithinAt (WU B J ε)
      (J s*U (shifted B J ε) s+shifted B J ε s*WU B J ε s) (Icc 0 R) s:=
  response (left_data CB CJ).1 (left_data CB CJ).2.1 (left_data CB CJ).2.2 1 ε hR hs

theorem actual_V_response {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J){R:ℝ}(hR:0≤R)
    {s:ℝ}(hs:s∈Icc 0 R)(ε:ℝ):
    HasDerivWithinAt (WV B J ε)
      (-(V (shifted B J ε) s*J s)-(WV B J ε s*shifted B J ε s)) (Icc 0 R) s:=by
  rw [sub_eq_add_neg]
  exact response (right_data CB CJ).1 (right_data CB CJ).2.1 (right_data CB CJ).2.2 1 ε hR hs

theorem actual_inverse_jet {B J:ℝ→A}(CB:Continuous B)(CJ:Continuous J){s:ℝ}(hs:0≤s)(ε:ℝ):
    WV B J ε s= -(V (shifted B J ε) s*WU B J ε s*V (shifted B J ε) s):=by
  have H:= (actual_V_parameter CB CJ hs ε).fun_mul (actual_U_parameter CB CJ hs ε)
  have E:(fun ε=>V (shifted B J ε) s*U (shifted B J ε) s)=(fun _=> (1:A)):=by
    funext ε
    exact (actual_inverse (shifted_cont CB CJ ε) hs ⟨hs,le_rfl⟩).1
  rw [E] at H
  have K:=H.unique (hasDerivAt_const ε (1:A))
  have K1:=congrArg (fun x:A=>x*V (shifted B J ε) s) K
  simp only [add_mul,zero_mul] at K1
  rw [mul_assoc (WV B J ε s),(actual_inverse (shifted_cont CB CJ ε) hs ⟨hs,le_rfl⟩).2,mul_one] at K1
  exact eq_neg_of_add_eq_zero_left K1

#print axioms actual_U_parameter
#print axioms actual_U_response
#print axioms actual_inverse_jet
end AdS5CFT4.Gauge.NonAbelianWilson
