import AdS5CFT4.Gauge.KKNonAbelianFrame
/-! Bind the actual round-fibre DY metric to the true triangular
coordinate Gram determinant. The coefficient C_{iμ} is measured
from the complete tangent frame, not an independent metric
ansatz; the full real tangent vector recovers from its frame
components by square orthogonality. -/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix
open scoped BigOperators

def put(V:T→Vec)(u:T→ℝ):Vec:=fun a=>∑i:T,V i a*u i
def coords(V:T→Vec)(w:Vec):T→ℝ:=fun i=>dot (V i) w

theorem actual_put_frame(y:Vec)(V:T→Vec)(u:T→ℝ):
    put V u=(fullFrame y V)*ᵥ(Fin.cases 0 u):=by
  funext a
  unfold put fullFrame Matrix.mulVec dotProduct
  rw [Fin.sum_univ_succ]
  simp

theorem actual_full_coordinates(y:Vec)(V:T→Vec)(w:Vec)(hw:tangent y w):
    (fullFrame y V)ᵀ*ᵥw=Fin.cases 0 (coords V w):=by
  funext i
  rw [actual_frame_component]
  cases i using Fin.cases with
  | zero => exact hw
  | succ i => rfl

theorem actual_tangent_resolution(y:Vec)(V:T→Vec)(hf:orthFrame y V)(w:Vec)(hw:tangent y w):
    put V (coords V w)=w:=by
  rw [actual_put_frame y,←actual_full_coordinates y V w hw,Matrix.mulVec_mulVec]
  have E:(fullFrame y V)*(fullFrame y V)ᵀ=1:=mul_eq_one_comm.mp hf
  rw [E,Matrix.one_mulVec]

theorem actual_frame_dot(y:Vec)(V:T→Vec)(hf:orthFrame y V)(u v:T→ℝ):
    dot (put V u) (put V v)=u ⬝ᵥ v:=by
  rw [actual_put_frame y,actual_put_frame y]
  let O:=fullFrame y V
  change (O*ᵥ(Fin.cases 0 u)) ⬝ᵥ (O*ᵥ(Fin.cases 0 v))=u ⬝ᵥ v
  have A:=Matrix.dotProduct_transpose_mulVec O (Fin.cases 0 v) (O*ᵥ(Fin.cases 0 u))
  rw [Matrix.mulVec_mulVec,show Oᵀ*O=1 from hf,Matrix.one_mulVec] at A
  rw [←A,Matrix.dotProduct_comm]
  unfold dotProduct
  rw [Fin.sum_univ_succ]
  simp
theorem put_add(V:T→Vec)(u v:T→ℝ):put V (u+v)=put V u+put V v:=by
  funext a
  unfold put
  simp [Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem actual_DY_frame(B:Conn)(hb:∀μ,skew (B μ))(y:Vec)(V:T→Vec)(hf:orthFrame y V)
    (x:Base)(u:T→ℝ):
    verticalPart B x y (put V u)=put V (u+gaugeMatrix B y V*ᵥx):=by
  have H (μ:X):action (B μ) y=put V (coords V (action (B μ) y)):=
    (actual_tangent_resolution y V hf _ (generator_tangent _ (hb μ) y)).symm
  rw [put_add]
  funext a
  unfold verticalPart
  simp only [Pi.add_apply]
  congr 1
  simp_rw [H]
  unfold put coords gaugeMatrix Matrix.mulVec dotProduct
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro μ _
  ring

def pack(x:Base)(u:T→ℝ):Total→ℝ:=Sum.elim x u
theorem triangular_coordinates(C:Matrix T X ℝ)(x:Base)(u:T→ℝ):
    triangular C*ᵥpack x u=pack x (u+C*ᵥx):=by
  unfold triangular pack
  rw [Matrix.fromBlocks_mulVec]
  simp
  funext i
  cases i <;> simp [Function.comp_def,add_comm]
theorem adapted_coordinates(g:BMat)(L:ℝ)(x:Base)(u:T→ℝ):
    adaptedMetric g L*ᵥpack x u=pack (g*ᵥx) ((L^2)•u):=by
  unfold adaptedMetric pack
  rw [Matrix.fromBlocks_mulVec]
  simp [Function.comp_def,Matrix.smul_mulVec,Matrix.one_mulVec]

theorem actual_metric_readout(g:BMat)(B:Conn)(L:ℝ)(y:Vec)(V:T→Vec)
    (hf:orthFrame y V)(hb:∀μ,skew (B μ))(x z:Base)(u v:T→ℝ):
    pack x u ⬝ᵥ (coordinateMetric g (gaugeMatrix B y V) L*ᵥpack z v)=
      bundleMetric g B L y x z (put V u) (put V v):=by
  unfold coordinateMetric
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_transpose_mulVec,
    triangular_coordinates,triangular_coordinates,adapted_coordinates]
  unfold bundleMetric
  rw [actual_DY_frame B hb y V hf x u,actual_DY_frame B hb y V hf z v,actual_frame_dot y V hf]
  unfold pack dotProduct basePair
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.smul_apply,smul_eq_mul,Matrix.mulVec,dotProduct,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro μ _
    apply Finset.sum_congr rfl
    intro ν _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring
#print axioms actual_tangent_resolution
#print axioms actual_DY_frame
#print axioms actual_metric_readout
end AdS5CFT4.Gauge.KKNonAbelian
