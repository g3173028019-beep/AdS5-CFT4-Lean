import AdS5CFT4.Gauge.ChaosEulerIntegral
import Mathlib.Analysis.Analytic.Constructions
/-! # Parameter-dependent ingoing and normalizable regular-singular resolvent
One component has a prescribed endpoint value; the other has indicial
exponent −m+c with m=1 or 2. All regular coefficients need merely be
bounded: an exponential weight gives an inverse on the whole chosen
half-interval, rather than treating a local germ as a global solution. -/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Euler
open Real Complex Set Filter
open AdS5CFT4.Gauge.BulkSound
open scoped ContDiff Topology
abbrev X:=S×S
abbrev Op:=X→L[ℂ] X
abbrev Row:=X→L[ℂ] S
def fst:Row:=ContinuousLinearMap.fst ℂ S S
def snd:Row:=ContinuousLinearMap.snd ℂ S S
def row (A B:S):Row:=(mulOp A).comp fst+(mulOp B).comp snd
def step (n:ℕ) (σ:ℝ) (c:ℂ) (A B C D:S):Op:=((prim 0 σ).comp (row A B)).prod
  ((prim (n+1) σ).comp (row C D)+c•(damp n σ).comp snd)
def total (A B C D:S):=‖A‖+‖B‖+‖C‖+‖D‖
theorem row_bound (A B:S) (y:X):‖row A B y‖≤(‖A‖+‖B‖)*‖y‖:=by
  change ‖A*y.1+B*y.2‖≤_
  have h:=norm_add_le (A*y.1) (B*y.2)
  rw [add_mul]
  exact h.trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_fst_le y) (norm_nonneg _))) ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (norm_snd_le y) (norm_nonneg _))))
theorem step_bound (n:ℕ) {σ:ℝ} (s:0<σ) (c:ℂ) (A B C D:S):
    ‖step n σ c A B C D‖≤(1/σ)*total A B C D+‖c‖:=by
  have nn:0≤total A B C D:=by unfold total;positivity
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro y
  have F:=prim_bound 0 s (row A B y)
  have H:=prim_bound (n+1) s (row C D y)
  rw [Prod.norm_def,max_le_iff];constructor
  · change ‖prim 0 σ (row A B y)‖≤_;apply F.trans
    calc (1/σ)*‖row A B y‖≤(1/σ)*((‖A‖+‖B‖)*‖y‖):=mul_le_mul_of_nonneg_left (row_bound A B y) (by positivity)
         _≤_:=by rw [←mul_assoc];gcongr;unfold total;nlinarith [mul_nonneg (by positivity:0≤1/σ) (norm_nonneg C),mul_nonneg (by positivity:0≤1/σ) (norm_nonneg D),norm_nonneg c]
  · change ‖prim (n+1) σ (row C D y)+c•damp n σ y.2‖≤_
    apply (norm_add_le _ _).trans;rw [norm_smul,add_mul]
    apply add_le_add
    · apply H.trans;apply (mul_le_mul_of_nonneg_left (row_bound C D y) (by positivity:0≤1/σ)).trans;rw [←mul_assoc];gcongr;unfold total;linarith [norm_nonneg A,norm_nonneg B]
    · exact mul_le_mul_of_nonneg_left ((damp_bound n s _).trans (norm_snd_le y)) (norm_nonneg c)
theorem choose_weight (n:ℕ) {c:ℂ} (hc:‖c‖<1) (A B C D:S):
    ∃σ:ℝ,0<σ ∧ ‖step n σ c A B C D‖<1:=by
  let K:=total A B C D
  have p:0≤K:=by unfold K total;positivity
  let σ:ℝ:=(K+1)/(1-‖c‖)
  have s:0<σ:=div_pos (by linarith) (sub_pos.mpr hc)
  refine ⟨σ,s,(step_bound n s c A B C D).trans_lt ?_⟩
  change 1/σ*K+‖c‖<1;dsimp [σ];field_simp [show K+1≠0 by linarith,show 1-‖c‖≠0 by linarith];linarith
def solution (T:Op) (J:X):X:=Ring.inverse (1-T:Op) J
theorem fixed {T:Op} (ok:‖T‖<1) (J:X):solution T J-T (solution T J)=J:=by
  have h:((1-T)*Ring.inverse (1-T):Op)=1:=by rw [NormedRing.inverse_one_sub T ok];exact (Units.oneSub T ok).mul_inv
  exact congrArg (fun Z:Op=>Z J) h
theorem unique {T:Op} (ok:‖T‖<1) (J y:X) (eq:y-T y=J):y=solution T J:=by
  have h:= (Units.oneSub T ok).inv_mul
  have Q:(Ring.inverse (1-T)*(1-T):Op)=1:=by rw [NormedRing.inverse_one_sub T ok];exact h
  have H:=congrArg (fun Z:Op=>Z y) Q
  change solution T (y-T y)=y at H;simpa only [eq] using H.symm
theorem analytic_solution {E:Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {p:E} {T:E→Op} {J:E→X} (ok:‖T p‖<1) (h:ContDiffAt ℂ ω T p) (j:ContDiffAt ℂ ω J p):
    ContDiffAt ℂ ω (fun z=>solution (T z) (J z)) p:=by
  have iu:IsUnit ((1:Op)-T p):=(Units.oneSub (T p) ok).isUnit
  have v:ContDiffAt ℂ ω (@Ring.inverse Op _) (↑iu.unit:Op):=(analyticAt_inverse (A:=Op) (𝕜:=ℂ) iu.unit).contDiffAt
  rw [iu.unit_spec] at v
  exact (v.comp p (contDiffAt_const.sub h)).clm_apply j
#print axioms choose_weight
#print axioms analytic_solution
end AdS5CFT4.Gauge.Chaos.Euler
