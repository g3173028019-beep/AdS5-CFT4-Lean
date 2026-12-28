import AdS5CFT4.SUSY.RieszKatoContinuity
import Mathlib.Analysis.ODE.ExistUnique
/-! Local actual matrix ODE U'=K(t)U through a genuine bounded
time-dependent Kato generator. A small compact neighborhood obeys the
literal Picard--Lindelöf hypotheses with norm and Lipschitz constants
from matrix multiplication, not a postulated unitary transporter. -/
noncomputable section
namespace AdS5CFT4.SUSY.Riesz
open Matrix BigOperators Complex Metric Set Filter
open scoped Topology Matrix.Norms.Operator NNReal
variable {J:Type*} [Fintype J] [DecidableEq J]

theorem actual_local_matrix_ODE(K:ℝ→Mat J)(t η:ℝ)(hη:0<η)
    (CK:∀s∈ball t η,ContinuousAt K s):
    ∃δ>0,δ<η ∧ ∃U:ℝ→Mat J,U t=1 ∧
      ∀s∈Ioo (t-δ) (t+δ),HasDerivAt U (K s*U s) s:=by
  let M:ℝ≥0:=⟨‖K t‖+1,by positivity⟩
  have MT:0<(M:ℝ):=by change 0<‖K t‖+1;positivity
  have E:∀ᶠ s in 𝓝 t,‖K s‖<(M:ℝ):=
    (CK t (mem_ball_self hη)).norm.tendsto.eventually (Iio_mem_nhds (by change ‖K t‖<‖K t‖+1;linarith))
  obtain ⟨ε,hε,W⟩:=Metric.mem_nhds_iff.mp E
  let L:ℝ≥0:=M*⟨‖(1:Mat J)‖+1,by positivity⟩
  have LT:0<(L:ℝ):=by dsimp [L];exact mul_pos MT (by positivity)
  let δ:=min (η/2) (min (ε/2) (1/(2*(L:ℝ))))
  have hd:0<δ:=by dsimp [δ];positivity
  have dη:δ<η:=lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have dε:δ<ε:=lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  have dL:δ≤1/(2*(L:ℝ)):=(min_le_right _ _).trans (min_le_right _ _)
  have bt(s:ℝ)(hs:s∈Icc (t-δ) (t+δ)):dist s t≤δ:=by
    rw [Real.dist_eq,abs_le]
    exact ⟨by linarith [hs.1],by linarith [hs.2]⟩
  let t₀:Icc (t-δ) (t+δ):=⟨t,by constructor <;> linarith⟩
  have hPL:IsPicardLindelof (fun s A=>K s*A) t₀ (1:Mat J) 1 0 L M:=by
    constructor
    · intro s hs
      have B:‖K s‖≤(M:ℝ):=(W (lt_of_le_of_lt (bt s hs) dε)).le
      apply LipschitzWith.lipschitzOnWith
      apply LipschitzWith.of_dist_le_mul
      intro A B'
      rw [dist_eq_norm,dist_eq_norm,←mul_sub]
      exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right B (norm_nonneg _))
    · intro A _
      intro s hs
      exact ((CK s (lt_of_le_of_lt (bt s hs) dη)).mul continuousAt_const).continuousWithinAt
    · intro s hs A hA
      have B:‖K s‖≤(M:ℝ):=(W (lt_of_le_of_lt (bt s hs) dε)).le
      have Q:‖A‖≤‖(1:Mat J)‖+1:=by
        have X:‖A-(1:Mat J)‖≤1:=by simpa [dist_eq_norm] using hA
        calc
          ‖A‖=‖A-1+1‖:=by rw [sub_add_cancel]
          _≤‖A-1‖+‖(1:Mat J)‖:=norm_add_le _ _
          _≤_:=by linarith
      exact (norm_mul_le _ _).trans (by change _≤(M:ℝ)*(‖(1:Mat J)‖+1);gcongr)
    · change (L:ℝ)*max (t+δ-t) (t-(t-δ))≤1-0
      rw [show t+δ-t=δ by ring,show t-(t-δ)=δ by ring,max_self,sub_zero]
      have D':δ*(2*(L:ℝ))≤1:=(le_div_iff₀ (by positivity)).mp dL
      nlinarith
  obtain ⟨U,E₀,E⟩:=hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨δ,hd,dη,U,E₀,?_⟩
  intro s hs
  exact (E s (Ioo_subset_Icc_self hs)).hasDerivAt (mem_of_superset
    (isOpen_Ioo.mem_nhds hs) Ioo_subset_Icc_self)

#print axioms actual_local_matrix_ODE
end AdS5CFT4.SUSY.Riesz
