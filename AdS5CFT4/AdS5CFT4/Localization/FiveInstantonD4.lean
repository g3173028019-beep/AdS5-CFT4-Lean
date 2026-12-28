import Mathlib
/-! # Independent D4 DBI/WZ normalization of a unit dissolved D0
A genuine static magnetic block in the flat Lorentzian five-dimensional
worldvolume, with ℓ=√α', T₄=μ₄/g_s and Tr(T_aT_b)=δ_ab/2.
The coefficient of a single diagonal physical curvature B² is 1/g₅²,
since the standard matrix action is −Tr(F²)/(2g₅²).
The WZ coefficient μ₄(2πα')²/2 multiplies C₁∧Tr(F∧F).
Physical D-brane actions and D0/M-theory radius identification are inputs;
the determinant, low-field coefficient and conserved integer charge
normalization are independently computed here. See 1110.2175 §2 and
1105.3740 §2 for conventions (the latter uses a different trace factor).
-/
open Real Matrix Filter Set
open scoped Topology
noncomputable section
namespace AdS5CFT4.Localization.FiveInstanton
def mu4(l:ℝ):ℝ:=1/((2*π)^4*l^5)
def T4(gs l:ℝ):ℝ:=mu4 l/gs
def mu0(l:ℝ):ℝ:=1/l
def T0(gs l:ℝ):ℝ:=mu0 l/gs
def fieldScale(l:ℝ):ℝ:=2*π*l^2
def magneticDBI(s:ℝ):Matrix (Fin 3⊕Fin 2) (Fin 3⊕Fin 2) ℝ:=
    fromBlocks (diagonal ![-1,1,1]) 0 0 !![1,s;-s,1]
theorem actual_det5(s:ℝ):-(magneticDBI s).det=1+s^2:=by
  simp [magneticDBI,det_fromBlocks_zero₂₁,det_diagonal,det_fin_two_of,Fin.prod_univ_succ]
  ring
def D4excess(gs l B:ℝ):ℝ:=T4 gs l*(sqrt (-(magneticDBI (fieldScale l*B)).det)-1)
theorem actual_quadratic_D4{gs l:ℝ}(hg:0<gs)(hl:0<l):
    Tendsto (fun B:ℝ↦D4excess gs l B/B^2) (𝓝[≠] 0)
      (𝓝 (T4 gs l*(fieldScale l)^2/2)):=by
  let f:=fun B:ℝ↦T4 gs l*(fieldScale l)^2/(sqrt (1+(fieldScale l*B)^2)+1)
  have C:Continuous f:=by
    have D:Continuous (fun B:ℝ↦sqrt (1+(fieldScale l*B)^2)+1):=by fun_prop
    have S:∀B:ℝ,sqrt (1+(fieldScale l*B)^2)+1≠0:=by intro B;positivity
    exact (continuous_const (y:=T4 gs l*(fieldScale l)^2)).div D S
  have F:f 0=T4 gs l*(fieldScale l)^2/2:=by simp [f];ring
  rw [←F]
  apply C.continuousWithinAt.tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with B HB
  have BN:B≠0:=HB
  have S:sqrt (1+(fieldScale l*B)^2)+1≠0:=by positivity
  have Q:(sqrt (1+(fieldScale l*B)^2))^2=1+(fieldScale l*B)^2:=sq_sqrt (by positivity)
  unfold f D4excess
  rw [actual_det5]
  field_simp [S,BN]
  rw [mul_pow] at Q
  linear_combination -(T4 gs l)*Q
def g5Sq(gs l:ℝ):ℝ:=8*π^2*gs*l
theorem quadratic_coupling{gs l:ℝ}(hg:0<gs)(hl:0<l):
    T4 gs l*(fieldScale l)^2/2=1/g5Sq gs l:=by
  unfold T4 mu4 fieldScale g5Sq
  field_simp [hg.ne',hl.ne',pi_ne_zero] <;> ring
theorem physical_dbilimit{gs l:ℝ}(hg:0<gs)(hl:0<l):
    Tendsto (fun B:ℝ↦D4excess gs l B/B^2) (𝓝[≠] 0) (𝓝 (1/g5Sq gs l)):=by
  rw [←quadratic_coupling hg hl]
  exact actual_quadratic_D4 hg hl
theorem WZ_D0_charge{l:ℝ}(hl:0<l)(k:ℤ):
    mu4 l*(fieldScale l)^2/2*(8*π^2*(k:ℝ))=mu0 l*(k:ℝ):=by
  unfold mu4 mu0 fieldScale
  field_simp [hl.ne',pi_ne_zero] <;> ring
theorem mass_matches_D0{gs l:ℝ}(hg:0<gs)(hl:0<l):
    8*π^2/g5Sq gs l=T0 gs l ∧ T0 gs l=1/(gs*l):=by
  unfold g5Sq T0 mu0
  constructor <;> field_simp [hg.ne',hl.ne',pi_ne_zero] <;> ring
#print axioms actual_det5
#print axioms physical_dbilimit
#print axioms WZ_D0_charge
#print axioms mass_matches_D0
end AdS5CFT4.Localization.FiveInstanton
