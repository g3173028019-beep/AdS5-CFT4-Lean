import AdS5CFT4.Moduli.GlobalKGRotationGeometry
import AdS5CFT4.Moduli.GlobalKGMultiplicity
import AdS5CFT4.Moduli.GlobalKGEquation
import Mathlib.Analysis.SpecificLimits.Normed
/-! Selected linear scalar one-particle rotating Gibbs trace. The
physical equal-plane angular charge comes from the true Hopf generator.
Use dimensionless inverse temperature β=β_phys/L and w=L Ω. Any
orthogonal charge eigenbasis of the selected finite-rank angular
layers satisfies the proved charge bound. The exact multiplicity per
energy level is known; no assertion of completeness of all global
linear boundary conditions or the interacting SYM thermal trace. -/
noncomputable section
namespace AdS5CFT4.Moduli.GlobalKG
open Real Filter Finset Angular
open scoped BigOperators Topology

theorem physical_charge_energy(l n:ℕ)(Δ w q:ℝ)(p:Angular.Harmonic l)(pn:p.val.val≠0)
    (eig:Angular.chargeOp p.val.val=MvPolynomial.C (q:ℂ)*p.val.val):
    Δ+(1-|w|)*l+2*n≤omega Δ l n-w*q:=by
  have e:=Angular.actual_charge_bound l p.val.val p.val.property pn q eig
  have a:|q|≤l:=abs_le.2 e
  have h:w*q≤|w| *l:=
    (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left a (abs_nonneg _))
  unfold omega
  linarith

/-- Abstract enumeration of actual charge eigenstates within each
verified selected finite-dimensional level: every allowed mode has
|q|≤l≤k. The result is independent of basis-level degeneracies. -/
def rotatingLevel(β Δ w:ℝ)(charges:∀k:ℕ,Fin ((k+3).choose 3)→ℝ)(k:ℕ):ℝ:=
  ∑i:Fin ((k+3).choose 3),exp (-β*(Δ+k-w*charges k i))
theorem rotatingLevel_bound {β:ℝ}(bp:0<β)(Δ w:ℝ)
    (charges:∀k:ℕ,Fin ((k+3).choose 3)→ℝ)(hb:∀k i,|charges k i|≤k)(k:ℕ):
    rotatingLevel β Δ w charges k≤exp (-β*Δ)*(((k+3).choose 3:ℝ)*exp (-β*(1-|w|))^k):=by
  have e(i:Fin ((k+3).choose 3)):
      exp (-β*(Δ+k-w*charges k i))≤exp (-β*(Δ+(1-|w|)*k)):=by
    apply exp_le_exp.mpr
    have h:w*charges k i≤|w| *k:=
      (le_abs_self _).trans (by rw [abs_mul];exact mul_le_mul_of_nonneg_left (hb k i) (abs_nonneg _))
    have q:=mul_le_mul_of_nonneg_left h bp.le
    nlinarith
  unfold rotatingLevel
  calc
    _≤∑_:Fin ((k+3).choose 3),exp (-β*(Δ+(1-|w|)*k)):=sum_le_sum (fun i _=>e i)
    _=_:=by
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      rw [show -β*(Δ+(1-|w|)*k)=-β*Δ+(k:ℝ)*(-β*(1-|w|)) by ring,exp_add,exp_natCast_mul]
      ring

theorem subcritical_selected_trace {β w:ℝ}(bp:0<β)(hw:|w|<1)(Δ:ℝ)
    (charges:∀k:ℕ,Fin ((k+3).choose 3)→ℝ)(hb:∀k i,|charges k i|≤k):
    Summable (rotatingLevel β Δ w charges):=by
  have z:‖exp (-β*(1-|w|))‖<1:=by
    rw [Real.norm_of_nonneg (exp_pos _).le]
    exact exp_lt_one_iff.mpr (by have h:=mul_pos bp (sub_pos.mpr hw);nlinarith)
  have h:=((hasSum_choose_mul_geometric_of_norm_lt_one 3 z).summable).mul_left (exp (-β*Δ))
  apply Summable.of_nonneg_of_le (fun k=>sum_nonneg (fun _ _=> (exp_pos _).le))
    (rotatingLevel_bound bp Δ w charges hb) h

structure ActualModeAt(k:ℕ) where
  l:ℕ
  n:ℕ
  energy:l+2*n=k
  p:Angular.Harmonic l
  nonzero:p.val.val≠0
  q:ℝ
  eigen:Angular.chargeOp p.val.val=MvPolynomial.C (q:ℂ)*p.val.val
theorem exact_actual_mode_bound(k:ℕ)(m:ActualModeAt k):|m.q|≤k:=by
  have e:=Angular.actual_charge_bound m.l m.p.val.val m.p.val.property m.nonzero m.q m.eigen
  have a:|m.q|≤(m.l:ℝ):=abs_le.2 e
  have b:m.l≤k:=by have h:=m.energy;omega
  exact a.trans (by exact_mod_cast b)
/-- Every enumeration of actual charge eigenmodes of the verified
selected long scalar tower (when given the finite level basis) has
a convergent sum in the strict subcritical Gibbs region. The theorem
uses actual physical eigen-polynomials, not arbitrary guessed weights. -/
theorem actual_selected_basis_summable {β w:ℝ}(bp:0<β)(hw:|w|<1)(Δ:ℝ)
    (modes:∀k:ℕ,Fin ((k+3).choose 3)→ActualModeAt k):
    Summable (rotatingLevel β Δ w (fun k i=>(modes k i).q)):=by
  exact subcritical_selected_trace bp hw Δ _ (fun k i=>exact_actual_mode_bound k (modes k i))

def maxAligned(β Δ w:ℝ)(k:ℕ):ℝ:=exp (-β*(Δ+(1-|w|)*k))

theorem physical_aligned_mode(w Δ:ℝ)(k:ℕ):
    ∃s:Bool, (highestMode s k).val.val≠0 ∧
      chargeOp (highestMode s k).val.val=MvPolynomial.C (((k:ℝ)*rotationSign s):ℂ)*(highestMode s k).val.val ∧
      omega Δ k 0-w*((k:ℝ)*rotationSign s)=Δ+(1-|w|)*k:=by
  by_cases h:0≤w
  · refine ⟨true,highest_nonzero true k,highest_charge true k,?_⟩
    simp [omega,rotationSign,abs_of_nonneg h];ring
  · refine ⟨false,highest_nonzero false k,highest_charge false k,?_⟩
    have hn:w≤0:=le_of_not_ge h
    simp [omega,rotationSign,abs_of_nonpos hn];ring

theorem critical_or_supercritical_diverges {β w:ℝ}(bp:0<β)(hw:1≤|w|)(Δ:ℝ):
    ¬Summable (maxAligned β Δ w):=by
  intro h
  have z:=h.tendsto_atTop_zero
  have a(k:ℕ):exp (-β*Δ)≤maxAligned β Δ w k:=by
    unfold maxAligned
    apply exp_le_exp.mpr
    have p:=mul_nonneg (mul_nonneg bp.le (sub_nonneg.mpr hw)) (show 0≤(k:ℝ) by positivity)
    nlinarith
  have e:exp (-β*Δ)≤0:=le_of_tendsto_of_tendsto' tendsto_const_nhds z a
  exact (not_le_of_gt (exp_pos _)) e

#print axioms physical_charge_energy
#print axioms subcritical_selected_trace
#print axioms physical_aligned_mode
#print axioms critical_or_supercritical_diverges
end AdS5CFT4.Moduli.GlobalKG
