import AdS5CFT4.Perturbative.MirrorDrivingBounds
import AdS5CFT4.Perturbative.MagnonShellDimension
import Mathlib.Analysis.PSeries
/-! # Exact convergence threshold of the unsigned free mirror tower.
Two copies of the actual 4Q-dimensional short shell give (4Q)^2
ordinary polarizations. Ignore scattering and fermion signs on purpose.
The resulting positive one-particle Boltzmann tower is summable
for integer L≥3, and is not summable at L=1,2. Thus a claim that a bare
unsigned mirror gas reproduces the finite Konishi wrapping answer
would be invalid; the true transfer-matrix graded integrand matters.
This does not establish the full mirror TBA or its true convergence. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Mirror
open Real MeasureTheory Set Filter
open scoped Interval
set_option backward.isDefEq.respectTransparency false
def unsignedDensity (g:ℝ) (Q L:ℕ):ℝ:=(Module.finrank ℂ (SymmetricOsc.shellSpace Q):ℝ)^2*
  ((∫v:ℝ,mirrorWeight g Q L v)/(2*π))
theorem unsigned_actual (g:ℝ) {Q:ℕ} (N:0<Q) (L:ℕ):
    unsignedDensity g Q L=16*(Q:ℝ)^2*((∫v:ℝ,mirrorWeight g Q L v)/(2*π)):=by
  unfold unsignedDensity;rw [SymmetricOsc.genuine_shell_dimension Q N];push_cast;ring
theorem unsigned_nonneg (g:ℝ) {Q:ℕ} (N:0<Q) (L:ℕ):0≤unsignedDensity g Q L:=by
  rw [unsigned_actual _ N]
  apply mul_nonneg (by positivity)
  exact div_nonneg (integral_nonneg (fun v=> (mirrorWeight_pos _ _ _ _).le)) (by positivity)
theorem unsigned_upper {g:ℝ} (G:0<g) {Q L:ℕ} (N:0<Q) (H:3≤L):
    unsignedDensity g Q L≤3*(2*g)^6/(Q:ℝ)^3:=by
  have P:0<(Q:ℝ):=by exact_mod_cast N
  have B (v:ℝ):mirrorWeight g Q L v≤(2*g)^6*Konishi.moment (Q:ℝ) 3 v:=by
    calc
      _≤mirrorWeight g Q 3 v:=mirrorWeight_antitone G N H _
      _≤(2*g)^(2*3)/((Q:ℝ)^2+v^2)^3:=mirrorWeight_upper G N 3 _
      _=_:=by unfold Konishi.moment;rw [add_comm];ring
  have I:=integral_mono (mirror_weight_L1 G N (by omega : 1≤L))
    ((rational_moment_three N).1.const_mul ((2*g)^6)) B
  rw [integral_const_mul] at I
  have C:=div_le_div_of_nonneg_right I (show 0≤2*π by positivity)
  rw [show (2*g)^6*(∫v:ℝ,Konishi.moment (Q:ℝ) 3 v)/(2*π)=
    (2*g)^6*((∫v:ℝ,Konishi.moment (Q:ℝ) 3 v)/(2*π)) by ring,(rational_moment_three N).2] at C
  rw [unsigned_actual g N]
  calc
    _≤16*(Q:ℝ)^2*((2*g)^6*(3/(16*(Q:ℝ)^5))):=mul_le_mul_of_nonneg_left C (by positivity)
    _=_:=by field_simp [P.ne'] <;>ring
theorem central_interval_lower {g:ℝ} (G:0<g) {Q L:ℕ} (N:0<Q) (H:1≤L):
    2*(Q:ℝ)/(((1+1/g)*(Q:ℝ))^(2*L))≤∫v:ℝ,mirrorWeight g Q L v:=by
  have P:0<(Q:ℝ):=by exact_mod_cast N
  let c:ℝ:=1/(((1+1/g)*(Q:ℝ))^(2*L))
  have A:(∫v in -(Q:ℝ)..(Q:ℝ),c) ≤ (∫v in -(Q:ℝ)..(Q:ℝ),mirrorWeight g Q L v):=by
    apply intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ((mirrorWeight_cont g Q L).intervalIntegrable _ _)
    intro v V
    exact mirrorWeight_central_lower G N L (abs_le.mpr V)
  have B:(∫v in -(Q:ℝ)..(Q:ℝ),mirrorWeight g Q L v)≤∫v:ℝ,mirrorWeight g Q L v:=by
    rw [intervalIntegral.integral_of_le (show -(Q:ℝ)≤Q by linarith)]
    exact integral_mono_measure Measure.restrict_le_self (ae_of_all _ (fun v=>(mirrorWeight_pos g Q L v).le)) (mirror_weight_L1 G N H)
  calc
    _=∫v in -(Q:ℝ)..(Q:ℝ),c:=by rw [intervalIntegral.integral_const,smul_eq_mul];unfold c;ring
    _≤_:=A.trans B
theorem unsigned_lower_two {g:ℝ} (G:0<g) {Q:ℕ} (N:0<Q):
    (16/(π*(1+1/g)^4))/(Q:ℝ)≤unsignedDensity g Q 2:=by
  have P:0<(Q:ℝ):=by exact_mod_cast N
  have H:0<1+1/g:=by positivity
  have A:=div_le_div_of_nonneg_right (central_interval_lower G N (L:=2) (by norm_num)) (show 0≤2*π by positivity)
  rw [unsigned_actual _ N]
  calc
    _=16*(Q:ℝ)^2*((2*(Q:ℝ)/(((1+1/g)*(Q:ℝ))^(2*2)))/(2*π)):=by
      rw [show (2*2:ℕ)=4 by norm_num,mul_pow]
      field_simp [P.ne',pi_ne_zero,H.ne'] <;>ring
    _≤_:=mul_le_mul_of_nonneg_left A (by positivity)
def unsignedTower (g:ℝ) (L:ℕ) (n:ℕ):ℝ:=unsignedDensity g (n+1) L
theorem unsigned_tower_summable {g:ℝ} (G:0<g) {L:ℕ} (H:3≤L):Summable (unsignedTower g L):=by
  have S:= (Real.summable_one_div_nat_pow (p:=3)).mpr (by norm_num)
  have T:Summable (fun n:ℕ=>1/((n:ℝ)+1)^3):=by simpa using (summable_nat_add_iff 1).mpr S
  have A:Summable (fun n:ℕ=>3*(2*g)^6/((n:ℝ)+1)^3):=by
    convert T.mul_left (3*(2*g)^6) using 1 <;>funext n <;>ring
  apply Summable.of_nonneg_of_le (fun n=>unsigned_nonneg g (show 0<n+1 by omega) L) _ A
  intro n
  simpa [unsignedTower,Nat.cast_succ] using unsigned_upper G (Q:=n+1) (show 0<n+1 by omega) H
theorem unsigned_tower_two_diverges {g:ℝ} (G:0<g):¬Summable (unsignedTower g 2):=by
  intro S
  let c:ℝ:=16/(π*(1+1/g)^4)
  have P:0<c:=by unfold c;positivity
  have A:Summable (fun n:ℕ=>c/((n:ℝ)+1)):=by
    exact Summable.of_nonneg_of_le (fun _=>by positivity) (fun n=>by
      simpa [c,unsignedTower,Nat.cast_succ] using unsigned_lower_two G (Q:=n+1) (show 0<n+1 by omega)) S
  have B:Summable (fun n:ℕ=>1/((n:ℝ)+1)):=by
    convert A.mul_left c⁻¹ using 1
    funext n;field_simp [P.ne']
  have E:Summable (fun n:ℕ=>1/(n:ℝ)^1):=by
    apply (summable_nat_add_iff 1).mp
    simpa using B
  have F:1<(1:ℕ):=(Real.summable_one_div_nat_pow (p:=1)).mp E
  omega
theorem unsigned_tower_one_diverges {g:ℝ} (G:0<g):¬Summable (unsignedTower g 1):=by
  intro S
  apply (unsigned_tower_two_diverges G)
  apply Summable.of_nonneg_of_le (fun n=>unsigned_nonneg g (show 0<n+1 by omega) 2) _ S
  intro n
  unfold unsignedTower
  rw [unsigned_actual g (show 0<n+1 by omega),unsigned_actual g (show 0<n+1 by omega)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply integral_mono (mirror_weight_L1 G (show 0<n+1 by omega) (by norm_num))
    (mirror_weight_L1 G (show 0<n+1 by omega) (by norm_num))
  exact fun v=>mirrorWeight_antitone G (show 0<n+1 by omega) (by norm_num) v
theorem unsigned_tower_threshold {g:ℝ} (G:0<g) {L:ℕ} (N:0<L):
    Summable (unsignedTower g L) ↔ 3≤L:=by
  constructor
  · intro S
    by_contra! H
    interval_cases L
    · exact unsigned_tower_one_diverges G S
    · exact unsigned_tower_two_diverges G S
  · exact unsigned_tower_summable G
end AdS5CFT4.Perturbative.MagnonRep.Mirror
#print axioms AdS5CFT4.Perturbative.MagnonRep.Mirror.unsigned_tower_threshold
