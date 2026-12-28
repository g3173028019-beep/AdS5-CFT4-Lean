import AdS5CFT4.Moduli.LLMAxisOpticalGeometry
/-! Actual positive annular cell contributions. The geometric
coarse-graining error has an explicit telescoping bound from
monotonicity of the true disk differences. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Optical
open Real Finset Filter Set
open scoped BigOperators Topology

theorem step_formula {N:ℕ}(Np:0<N)(k:ℕ){y:ℝ}(yp:0<y):
    increment N k y=
    ((N:ℝ)⁻¹*y^2)/(((k:ℝ)/(N:ℝ)+y^2)*(((k:ℝ)+1)/(N:ℝ)+y^2)):=by
  have np:0<(N:ℝ):=by exact_mod_cast Np
  unfold increment cap
  field_simp [np.ne',show ((k:ℝ)/(N:ℝ)+y^2)≠0 by positivity,
      show (((k:ℝ)+1)/(N:ℝ)+y^2)≠0 by positivity] <;>ring

theorem step_pos {N:ℕ}(Np:0<N)(k:ℕ){y:ℝ}(yp:0<y):0< increment N k y:=by
  rw [step_formula Np k yp]
  positivity

theorem step_decrease {N:ℕ}(Np:0<N){k l:ℕ}(kl:k≤l){y:ℝ}(yp:0<y):
    increment N l y≤ increment N k y:=by
  rw [step_formula Np l yp,step_formula Np k yp]
  have np:0<(N:ℝ):=by exact_mod_cast Np
  have K:(k:ℝ)≤(l:ℝ):=by exact_mod_cast kl
  have A:(k:ℝ)/(N:ℝ)+y^2≤(l:ℝ)/(N:ℝ)+y^2:=by gcongr
  have B:((k:ℝ)+1)/(N:ℝ)+y^2≤((l:ℝ)+1)/(N:ℝ)+y^2:=by gcongr
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  exact mul_le_mul A B (by positivity) (by positivity)

theorem step_pair_sum (N m:ℕ)(y:ℝ):
    (∑j∈range m,(increment N (2*j) y+increment N (2*j+1) y))=
      cap (2*(m:ℝ)/(N:ℝ)) y-cap 0 y:=by
  induction m with
  | zero=>simp [cap]
  | succ m ih=>
    rw [sum_range_succ,ih]
    simp only [increment,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,Nat.cast_succ]
    have eq:2*(m:ℝ)+1+1=2*((m:ℝ)+1):=by ring
    rw [eq]
    ring

theorem step_telescopes (N m:ℕ)(y:ℝ):
    (∑j∈range m,(increment N (2*j) y-increment N (2*j+2) y))=
      increment N 0 y-increment N (2*m) y:=by
  induction m with
  | zero=>simp
  | succ m ih=>
    rw [sum_range_succ,ih,show 2*(m+1)=2*m+2 by omega]
    ring

theorem fill_total {N:ℕ}(Np:0<N)(y:ℝ):
    blackFill N y+whiteFill N y=cap 2 y:=by
  unfold blackFill whiteFill
  rw [←sum_add_distrib,step_pair_sum,show 2*(N:ℝ)/(N:ℝ)=2 by field_simp [show (N:ℝ)≠0 by exact_mod_cast Np.ne']]
  simp [cap]

theorem fill_difference {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    0≤blackFill N y-whiteFill N y ∧
    blackFill N y-whiteFill N y≤ increment N 0 y:=by
  unfold blackFill whiteFill
  rw [←sum_sub_distrib]
  constructor
  · exact sum_nonneg (fun j _=>sub_nonneg.mpr (step_decrease Np (by omega) yp))
  · calc
      _≤ ∑j∈range N,(increment N (2*j) y-increment N (2*j+2) y):=by
        apply sum_le_sum
        intro j _
        exact sub_le_sub_left (step_decrease Np (by omega) yp) _
      _≤ increment N 0 y:=by
        rw [step_telescopes]
        exact sub_le_self _ (step_pos Np _ yp).le

theorem inner_step {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    increment N 0 y= (N:ℝ)⁻¹/((N:ℝ)⁻¹+y^2):=by
  simp [increment,cap,one_div]

theorem black_contains_inner {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    increment N 0 y≤blackFill N y:=by
  unfold blackFill
  have H:=single_le_sum (f:=fun j=>increment N (2*j) y) (fun j _=>(step_pos Np _ yp).le)
    (mem_range.mpr Np)
  simpa using H

theorem black_range {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    0<blackFill N y ∧ blackFill N y<1:=by
  have B:=black_contains_inner Np yp
  refine ⟨(step_pos Np _ yp).trans_le B,?_⟩
  have W:0≤whiteFill N y:=sum_nonneg (fun _ _=>(step_pos Np _ yp).le)
  have T:=fill_total Np y
  have C:cap 2 y<1:=by
    unfold cap
    apply (div_lt_iff₀ (by positivity)).mpr
    nlinarith
  linarith

theorem half_grey_approximation {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    0≤blackFill N y-cap 2 y/2 ∧
      blackFill N y-cap 2 y/2≤1/(2*(N:ℝ)*y^2):=by
  have T:=fill_total Np y
  have D:=fill_difference Np yp
  have np:0<(N:ℝ):=by exact_mod_cast Np
  have U:increment N 0 y≤1/((N:ℝ)*y^2):=by
    rw [inner_step Np yp,show 1/((N:ℝ)*y^2)=(N:ℝ)⁻¹/y^2 by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (le_add_of_nonneg_left (by positivity))
  have U':1/((N:ℝ)*y^2)/2=1/(2*(N:ℝ)*y^2):=by ring
  constructor <;>linarith [D.1,D.2]

theorem half_axis_error {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    |blackFill N y-1/2|≤y^2/4+1/(2*(N:ℝ)*y^2):=by
  have D:=half_grey_approximation Np yp
  have G:0≤1/2-cap 2 y/2 ∧ 1/2-cap 2 y/2≤y^2/4:=by
    unfold cap
    have E:1/2-(2/(2+y^2))/2=y^2/(2*(2+y^2)):=by field_simp [show 2+y^2≠0 by positivity];ring
    rw [E]
    exact ⟨by positivity,div_le_div_of_nonneg_left (sq_nonneg y) (by norm_num) (by nlinarith)⟩
  have E:0≤1/(2*(N:ℝ)*y^2):=by positivity
  apply abs_le.mpr
  constructor <;>linarith [G.1,G.2,D.1,D.2]

theorem filling_complement_inner {N:ℕ}(Np:0<N){y:ℝ}(yp:0<y):
    1-blackFill N y≤(N:ℝ)*y^2:=by
  have A:=black_contains_inner Np yp
  rw [inner_step Np yp] at A
  have np:0<(N:ℝ):=by exact_mod_cast Np
  have E:1-(N:ℝ)⁻¹/((N:ℝ)⁻¹+y^2)=y^2/((N:ℝ)⁻¹+y^2):=by
    field_simp [np.ne',show (N:ℝ)⁻¹+y^2≠0 by positivity] <;>ring
  calc
    _≤1-(N:ℝ)⁻¹/((N:ℝ)⁻¹+y^2):=by linarith
    _=y^2/((N:ℝ)⁻¹+y^2):=E
    _≤y^2/(N:ℝ)⁻¹:=div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    _=_:=by simp [div_eq_mul_inv,mul_comm]

#print axioms fill_difference
#print axioms half_grey_approximation
#print axioms half_axis_error
#print axioms filling_complement_inner
end AdS5CFT4.Moduli.LLM.Optical
