import AdS5CFT4.Perturbative.GKPFermionWeightedFlux

/-! Actual positive ordered expansion for the physical weighted
fermion flux. Every coefficient is nonnegative for h ≥ 0; this yields
global lower bounds on the true finite-frequency transfer, not merely
the previously checked zero-frequency jet. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GKP.Lame
open Real Set MeasureTheory Filter
open scoped Topology Interval BigOperators
open AdS5CFT4.Perturbative.StringLax.Ordered
set_option backward.isDefEq.respectTransparency false

def fluxA(p:Modulus)(s x:ℝ):ℝ:=((zeroWave p s x)^2)⁻¹
def fluxB(p:Modulus)(s h x:ℝ):ℝ:=h*(zeroWave p s x)^2

theorem fluxA_cont(p:Modulus)(s:ℝ):Continuous (fluxA p s):=by
  have U:Continuous (zeroWave p s):=continuous_iff_continuousAt.mpr
    (fun x=>(zero_wave_jet p s x).continuousAt)
  exact (U.pow 2).inv₀ (fun x=>pow_ne_zero _ (zero_wave_pos p s x).ne')

theorem fluxB_cont(p:Modulus)(s h:ℝ):Continuous (fluxB p s h):=by
  have U:Continuous (zeroWave p s):=continuous_iff_continuousAt.mpr
    (fun x=>(zero_wave_jet p s x).continuousAt)
  exact continuous_const.mul (U.pow 2)

theorem fluxA_pos(p:Modulus)(s x:ℝ):0<fluxA p s x:=by
  unfold fluxA
  positivity [zero_wave_pos p s x]

theorem fluxB_nonneg(p:Modulus)(s h x:ℝ)(H:0≤h):0≤fluxB p s h x:=by
  unfold fluxB
  positivity

theorem weighted_term_coords(p:Modulus)(s h:ℝ)(v:Pair)(n:ℕ)(x:ℝ):
    (term (weightedGen p s h) v (n+1) x).1=
       (∫y in 0..x,fluxA p s y*(term (weightedGen p s h) v n y).2) ∧
    (term (weightedGen p s h) v (n+1) x).2=
       (∫y in 0..x,fluxB p s h y*(term (weightedGen p s h) v n y).1):=by
  have C:Continuous (fun y=>weightedGen p s h y (term (weightedGen p s h) v n y)):=
    (weightedGen_cont p s h).clm_apply (continuous_term (weightedGen_cont p s h) v n)
  have R:IntervalIntegrable (fun y=>weightedGen p s h y (term (weightedGen p s h) v n y)) volume 0 x:=C.intervalIntegrable 0 x
  constructor
  · change fstL (∫y in 0..x,weightedGen p s h y (term (weightedGen p s h) v n y))=_
    rw [←fstL.intervalIntegral_comp_comm R]
    rfl
  · change sndL (∫y in 0..x,weightedGen p s h y (term (weightedGen p s h) v n y))=_
    rw [←sndL.intervalIntegral_comp_comm R]
    rfl

theorem weighted_term_nonneg(p:Modulus)(s h:ℝ)(H:0≤h)(v:Pair)(V:0≤v.1 ∧ 0≤v.2)
    (n:ℕ){x:ℝ}(X:0≤x):
    0≤(term (weightedGen p s h) v n x).1 ∧ 0≤(term (weightedGen p s h) v n x).2:=by
  induction n generalizing x with
  | zero => exact V
  | succ n ih =>
    rw [(weighted_term_coords p s h v n x).1,(weighted_term_coords p s h v n x).2]
    constructor
    · exact intervalIntegral.integral_nonneg X (fun y hy=>mul_nonneg (fluxA_pos p s y).le (ih hy.1).2)
    · exact intervalIntegral.integral_nonneg X (fun y hy=>mul_nonneg (fluxB_nonneg p s h y H) (ih hy.1).1)

theorem weighted_summable(p:Modulus)(s h:ℝ)(v:Pair){x:ℝ}(X:0≤x):
    Summable (fun n=>term (weightedGen p s h) v n x):=by
  obtain ⟨M,A⟩:=isCompact_Icc (a:=0) (b:=x) |>.bddAbove_image
    (weightedGen_cont p s h).norm.continuousOn
  exact sum (le_max_left (0:ℝ) M)
    (fun y hy=>(A ⟨y,hy,rfl⟩).trans (le_max_right 0 M)) v ⟨X,le_rfl⟩

theorem first_diag_bound(p:Modulus)(s h:ℝ)(H:0≤h){x:ℝ}(X:0≤x):
    1+(term (weightedGen p s h) (1,0) 2 x).1≤
      (T (weightedGen p s h) (1,0) x).1:=by
  have S:Summable (fun n=>(term (weightedGen p s h) (1,0) n x).1):=
    (fstL.hasSum (weighted_summable p s h (1,0) X).hasSum).summable
  have E:(∑'n,(term (weightedGen p s h) (1,0) n x).1)=
      (T (weightedGen p s h) (1,0) x).1:=
    (fstL.hasSum (weighted_summable p s h (1,0) X).hasSum).tsum_eq
  rw [←E]
  calc
    _ = ∑n ∈ ({0,2}:Finset ℕ),(term (weightedGen p s h) (1,0) n x).1:=by simp [term]
    _ ≤ _ := S.sum_le_tsum _ (fun n _=>(weighted_term_nonneg p s h H (1,0) (by norm_num) n X).1)

theorem second_diag_bound(p:Modulus)(s h:ℝ)(H:0≤h){x:ℝ}(X:0≤x):
    1+(term (weightedGen p s h) (0,1) 2 x).2≤
      (T (weightedGen p s h) (0,1) x).2:=by
  have S:Summable (fun n=>(term (weightedGen p s h) (0,1) n x).2):=
    (sndL.hasSum (weighted_summable p s h (0,1) X).hasSum).summable
  have E:(∑'n,(term (weightedGen p s h) (0,1) n x).2)=
      (T (weightedGen p s h) (0,1) x).2:=
    (sndL.hasSum (weighted_summable p s h (0,1) X).hasSum).tsum_eq
  rw [←E]
  calc
    _ = ∑n ∈ ({0,2}:Finset ℕ),(term (weightedGen p s h) (0,1) n x).2:=by simp [term]
    _ ≤ _ := S.sum_le_tsum _ (fun n _=>(weighted_term_nonneg p s h H (0,1) (by norm_num) n X).2)

#print axioms weighted_term_nonneg
#print axioms first_diag_bound
#print axioms second_diag_bound
end AdS5CFT4.Perturbative.GKP.Lame
