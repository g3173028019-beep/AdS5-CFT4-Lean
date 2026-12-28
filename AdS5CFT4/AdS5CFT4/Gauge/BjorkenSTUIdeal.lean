import AdS5CFT4.Gauge.BjorkenSTUScale
import AdS5CFT4.Gauge.BjorkenSTUCurrent
import AdS5CFT4.Gauge.BjorkenLatePhysical
/-! Genuine local equilibrium ideal Bjorken cooling on a selected stable
three-R-charge STU branch. For arbitrary positive s₀ and independent
0≤jᵢ<s₀, construct actual state and solve the ORIGINAL covariant
stress and all three current Ward identities for every τ>0.
This is ideal (no viscous gradient) local-equilibrium hydrodynamics. -/
noncomputable section
namespace AdS5CFT4.Gauge.Bjorken
open Real AdS5CFT4.Moduli.STU
def cool (τ:ℝ):ℝ:=1/root3 τ
theorem cool_pos {τ:ℝ} (h:0<τ):0<cool τ:=by unfold cool;positivity [root3_pos h]
theorem cool_cube {τ:ℝ} (h:0<τ):cool τ^3=1/τ:=by unfold cool;rw [div_pow,one_pow,root3_cube h]
theorem cool_d {τ:ℝ} (h:0<τ):HasDerivAt cool (-cool τ/(3*τ)) τ:=by
  unfold cool
  apply ((hasDerivAt_const τ (1:ℝ)).fun_div (root3_d h) (root3_pos h).ne').congr_deriv
  field_simp [(root3_pos h).ne',h.ne'] <;>ring
def idealS (s₀ τ:ℝ):ℝ:=cool τ^3*s₀
def idealJ (j:Charge) (τ:ℝ):Charge:=scaleJ (cool τ) j
def idealE (L s₀:ℝ) (j:Charge) (τ:ℝ):ℝ:=cool τ^4*stuEnergy L s₀ j
def idealN (L:ℝ) (j:Charge) (i:Fin 3) (τ:ℝ):ℝ:=cool τ^3*stuCharge L j i
theorem ideal_energy_jet (L s₀:ℝ) (j:Charge) {τ:ℝ} (h:0<τ):
    HasDerivAt (idealE L s₀ j) (-4*idealE L s₀ j τ/(3*τ)) τ:=by
  apply (((cool_d h).pow 4).mul_const (stuEnergy L s₀ j)).congr_deriv
  unfold idealE
  field_simp [h.ne'] <;>ring
theorem ideal_charge_jet (L:ℝ) (j:Charge) (i:Fin 3) {τ:ℝ} (h:0<τ):
    HasDerivAt (idealN L j i) (-idealN L j i τ/τ) τ:=by
  apply (((cool_d h).pow 3).mul_const (stuCharge L j i)).congr_deriv
  unfold idealN
  field_simp [h.ne'] <;>ring
theorem ideal_actual_ward {L s₀:ℝ} (j:Charge) {X:Point} (h:0<X 0):
    (∀ν:Axis,divStress (idealE L s₀ j) (fun τ=>idealE L s₀ j τ/3) (fun τ=>idealE L s₀ j τ/3) X ν=0) ∧
    (∀i:Fin 3,currentDivergence (idealN L j i) X=0) :=by
  constructor
  · apply (conservation_iff h (ideal_energy_jet L s₀ j h)).mpr
    field_simp [h.ne'] <;>ring
  · intro i
    rw [actual_current_div h (ideal_charge_jet L j i h)];ring
theorem ideal_actual_equilibrium {L s₀:ℝ} (lp:0<L) (sp:0<s₀) (j:Charge) (jp:∀i,0≤j i) (js:∀i,j i<s₀)
    {τ:ℝ} (h:0<τ):
    let s:=idealS s₀ τ
    let q:=idealJ j τ
    let H:=backH s q
    let Q:=backQ s q
    stateEnergy Q L H=idealE L s₀ j τ ∧
    stateEntropy Q H=stuEntropy s₀/τ ∧
    Temp Q L H=cool τ*stuTemp L s₀ j ∧ 0<Temp Q L H ∧
    (∀i:Fin 3,stateCharge Q L H i=idealN L j i τ ∧
      chem Q L H i=cool τ*stuChem L s₀ j i) ∧
    (∀i:Fin 3,Q i/H^2=(j i/s₀)^2) ∧
    (∀r:ℝ,H<r→0<D Q (horizonM Q H) r):=by
  dsimp only
  have up:=cool_pos h
  have p:0 < idealS s₀ τ:=by unfold idealS;positivity
  have qn(i:Fin 3):0 ≤ idealJ j τ i:=by unfold idealJ scaleJ;positivity [jp i]
  have ql(i:Fin 3):idealJ j τ i < idealS s₀ τ:=by unfold idealJ scaleJ idealS;exact mul_lt_mul_of_pos_left (js i) (by positivity)
  obtain ⟨A,B,C,F⟩:=stu_actual_state lp p (idealJ j τ) qn
  obtain ⟨U,V,W,Z⟩:=scaled_stu lp up sp j
  have S:=stu_stable_low lp p (idealJ j τ) qn ql
  refine ⟨?_,?_,?_,S.1,?_,?_,S.2.2⟩
  · rw [A];exact U
  · rw [C]
    change stuEntropy (cool τ^3*s₀)=stuEntropy s₀/τ
    rw [W,cool_cube h];ring
  · rw [B];exact V
  · intro i
    rw [(F i).1,(F i).2]
    exact Z i
  · intro i
    rw [←charge_ratio (backH_pos p _) (backQ_nonneg _ _) i]
    obtain ⟨a,b,c⟩:=actual_back p (idealJ j τ) qn
    rw [b,c i];unfold idealJ scaleJ idealS
    field_simp [up.ne',sp.ne'] <;>ring
#print axioms ideal_actual_ward
#print axioms ideal_actual_equilibrium
end AdS5CFT4.Gauge.Bjorken
