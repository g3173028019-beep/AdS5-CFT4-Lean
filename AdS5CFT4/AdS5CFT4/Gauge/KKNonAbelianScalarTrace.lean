import AdS5CFT4.Gauge.KKNonAbelianScalarHodge
/-! Full local angular projection of the T=I scalar Bianchi source.
Every off-diagonal entry is tested by a pair of Cartesian axes;
every difference of diagonal entries by the actual normalized
sum axis and its orthogonal difference. Thus the five-horizontal
one-vertical condition is exactly vanishing 20' tracefree source
(no assumed spectral diagonalization or equal-charge truncation).
-/
noncomputable section
namespace AdS5CFT4.Gauge.KKNonAbelian
open Matrix Real
open scoped BigOperators

theorem dot_add_left(u v w:Vec):dot (u+v) w=dot u w+dot v w:=by
  unfold dot
  simp [Pi.add_apply,add_mul,Finset.sum_add_distrib]
theorem dot_add_right(u v w:Vec):dot u (v+w)=dot u v+dot u w:=by rw [dot_comm u, dot_add_left,dot_comm v u,dot_comm w u]
theorem dot_sub_right(u v w:Vec):dot u (v-w)=dot u v-dot u w:=by
  unfold dot
  simp [Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
theorem dot_smul_left(t:ℝ)(u v:Vec):dot (t•u) v=t*dot u v:=by
  unfold dot
  simp only [Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem dot_smul_right(t:ℝ)(u v:Vec):dot u (t•v)=t*dot u v:=by rw [dot_comm,dot_smul_left,dot_comm v u]
theorem matPair_vecAddRight(S:Mat)(u v w:Vec):matPair S u (v+w)=matPair S u v+matPair S u w:=by
  unfold matPair action
  rw [Matrix.mulVec_add]
  exact dot_add_right _ _ _
theorem matPair_vecScaleRight(S:Mat)(t:ℝ)(u v:Vec):matPair S u (t•v)=t*matPair S u v:=by
  unfold matPair action
  rw [Matrix.mulVec_smul]
  exact dot_smul_right _ _ _
theorem matPair_vecSubLeft(S:Mat)(u v w:Vec):matPair S (u-v) w=matPair S u w-matPair S v w:=by
  unfold matPair dot
  simp [Pi.sub_apply,sub_mul,Finset.sum_sub_distrib]

def sumAxis(i j:I):Vec:=(1/sqrt 2:ℝ)•(cartAxis i+cartAxis j)
def diffAxis(i j:I):Vec:=cartAxis i-cartAxis j
theorem actual_sum_axis_unit(i j:I)(h:i≠j):unit (sumAxis i j):=by
  unfold unit sumAxis
  rw [dot_smul_left,dot_smul_right,dot_add_left,dot_add_right,dot_add_right]
  simp_rw [cart_axis_dot]
  simp [cartAxis,h,Ne.symm h,div_eq_mul_inv]
  have E:(sqrt (2:ℝ))^2=2:=sq_sqrt (by norm_num)
  field_simp [sqrt_ne_zero'.mpr (by norm_num:0<(2:ℝ))]
  nlinarith
theorem actual_diff_axis_tangent(i j:I)(h:i≠j):tangent (sumAxis i j) (diffAxis i j):=by
  unfold tangent sumAxis diffAxis
  rw [dot_smul_left,dot_sub_right,dot_add_left,dot_add_left]
  simp_rw [cart_axis_dot]
  simp [cartAxis,h,Ne.symm h]

def pureTrace(S:Mat):Prop:=S=(S.trace/6)•(1:Mat)
theorem actual_all_angular_source_iff(S:Mat):
    (∀y w:Vec,unit y→tangent y w→matPair S w y=0) ↔ pureTrace S:=by
  constructor
  · intro H
    have off (i j:I)(hn:i≠j):S i j=0:=by
      have E:=H (cartAxis j) (cartAxis i) (cart_unit j) (cart_tangent j i (Ne.symm hn))
      rw [matPair_cart] at E
      exact E
    have diag (i j:I):S i i=S j j:=by
      by_cases h:i=j
      · subst j;rfl
      · have J:=H (sumAxis i j) (diffAxis i j) (actual_sum_axis_unit i j h) (actual_diff_axis_tangent i j h)
        unfold sumAxis diffAxis at J
        rw [matPair_vecScaleRight,matPair_vecAddRight,matPair_vecSubLeft,matPair_vecSubLeft,
          matPair_cart,matPair_cart,matPair_cart,matPair_cart,off i j h,off j i (Ne.symm h)] at J
        have hp:1/sqrt (2:ℝ)≠0:=by positivity
        exact sub_eq_zero.mp (by
          have M:1/sqrt (2:ℝ)*(S i i-S j j)=0:=by linear_combination J
          exact (mul_eq_zero.mp M).resolve_left hp)
    have T:S.trace=6*S 0 0:=by
      unfold Matrix.trace
      simp_rw [Matrix.diag_apply,diag _ 0]
      simp [I]
    unfold pureTrace
    rw [T]
    ext i j
    by_cases h:i=j
    · subst j
      rw [diag i 0]
      simp [Matrix.one_apply]
    · rw [off i j h]
      simp [Matrix.one_apply,h]
  · intro H y w hy hw
    unfold pureTrace at H
    rw [H,matPair_smul]
    unfold matPair action
    rw [Matrix.one_mulVec,dot_comm]
    rw [show dot y w=0 from hw,mul_zero]

theorem actual_Bianchi_scalar_iff {L:ℝ}(hL:0<L)(F:X→X→Mat)(ε:X→ℝ)(hf:∀μ ν,skew (F μ ν)):
    (∀y w:Vec,unit y→tangent y w→ raw_scalar_Bianchi L F ε y w=0)↔
      pureTrace (scalarSource F ε):=by
  simp_rw [actual_scalar_Bianchi_pair L F ε hf]
  rw [←actual_all_angular_source_iff]
  constructor
  · intro H y w hy hw
    exact (mul_eq_zero.mp (H y w hy hw)).resolve_left (pow_ne_zero _ hL.ne')
  · intro H y w hy hw
    rw [H y w hy hw,mul_zero]

def tracefree20(S:Mat):Mat:=S-(S.trace/6)•1
theorem pureTrace_iff_20_zero(S:Mat):pureTrace S↔tracefree20 S=0:=by
  unfold pureTrace tracefree20
  rw [sub_eq_zero]

theorem actual_20prime_source_constraint {L:ℝ}(hL:0<L)(F:X→X→Mat)(ε:X→ℝ)(hf:∀μ ν,skew (F μ ν)):
    (∀y w:Vec,unit y→tangent y w→ raw_scalar_Bianchi L F ε y w=0)↔
      tracefree20 (scalarSource F ε)=0:=by
  rw [actual_Bianchi_scalar_iff hL F ε hf,pureTrace_iff_20_zero]
#print axioms actual_all_angular_source_iff
#print axioms actual_20prime_source_constraint
end AdS5CFT4.Gauge.KKNonAbelian
