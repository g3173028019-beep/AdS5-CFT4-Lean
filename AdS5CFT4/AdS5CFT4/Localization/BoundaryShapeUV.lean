import AdS5CFT4.Localization.BoundaryShapeProfileLimits
/-! Actual logarithmic asymptotic of the original Waddell D5/NS5
quadrant pole at small reciprocal radius. Use the genuine artanh
inequality rather than an unchecked formal expansion. The coefficient
is valid for the original scaled polar coordinates, including
a varying angle staying positive even if its endpoint is an axis. -/
noncomputable section
open Real Filter Set Finset
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryShape

def oddRemainder(u:ℝ):ℝ:=(artanh u-u)/u^3
theorem odd_remainder_bounds{u:ℝ}(P:0<u)(U:u<1):
    1/3≤oddRemainder u∧oddRemainder u≤1/3+u^2/(1-u^2):=by
  have S:0<1-u^2:=by nlinarith
  have L:=sum_range_le_artanh P.le U 2
  have H:=artanh_le_sum_range_add P.le U 2
  norm_num [Finset.sum_range_succ] at L H
  unfold oddRemainder
  constructor
  · apply (le_div_iff₀ (pow_pos P 3)).mpr
    linarith
  · apply (div_le_iff₀ (pow_pos P 3)).mpr
    have E:(1/3+u^2/(1-u^2))*u^3=u^3/3+u^5/(1-u^2):=by ring
    rw [E]
    linarith

theorem odd_remainder_limit:Tendsto oddRemainder (𝓝[>] 0) (𝓝 (1/3)):=by
  have T:Tendsto (fun u:ℝ↦1/3+u^2/(1-u^2)) (𝓝[>] 0) (𝓝 (1/3)):=by
    have H:Tendsto (fun u:ℝ↦1/3+u^2/(1-u^2)) (𝓝 0) (𝓝 (1/3)):=by
      have C:ContinuousAt (fun u:ℝ↦1/3+u^2/(1-u^2)) 0:=by fun_prop (disch:=norm_num)
      simpa using C.tendsto
    exact H.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T ?_ ?_
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with u P U
    exact (odd_remainder_bounds P U).1
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ)<1))] with u P U
    exact (odd_remainder_bounds P U).2

def uvDen(l t:ℝ):ℝ:=1+l^2*t^2
def uvArg(l t c:ℝ):ℝ:=2*l*c*t/uvDen l t
def alpha(q A l:ℝ):ℝ:=4*A*l/q
def normH(q A l t c s:ℝ):ℝ:=h1 q A l (c/t) (s/t)/(q*(c/t))
def uvTail(q A l t c:ℝ):ℝ:=alpha q A l/uvDen l t*(-l^2+4*l^2*c^2/(uvDen l t)^2*oddRemainder (uvArg l t c))
theorem uvArg_pos{l t c:ℝ}(L:0<l)(T:0<t)(C:0<c):0<uvArg l t c:=by unfold uvArg uvDen;positivity
theorem uvArg_lt_one{l t c s:ℝ}(L:0<l)(T:0<t)(C:0<c)(S:0<s)(N:c^2+s^2=1):uvArg l t c<1:=by
  unfold uvArg uvDen
  apply (div_lt_one (by positivity)).mpr
  nlinarith only [sq_nonneg (l*t-c),sq_pos_of_pos S,N]

theorem uv_log_gap{l t c s:ℝ}(L:0<l)(T:0<t)(C:0<c)(S:0<s)(N:c^2+s^2=1):
    logPole (c/t+l) (s/t)-logPole (c/t-l) (s/t)=2*artanh (uvArg l t c):=by
  have U:=uvArg_lt_one L T C S N
  have P:=uvArg_pos L T C
  rw [artanh_eq_half_log ⟨by linarith, U.le⟩]
  unfold logPole
  rw [←log_div (by positivity) (by positivity)]
  have D:0<uvDen l t:=by unfold uvDen;positivity
  have H:0<1-uvArg l t c:=sub_pos.mpr U
  have A:((c/t+l)^2+(s/t)^2)=(uvDen l t+2*l*c*t)/t^2:=by
    unfold uvDen;field_simp [T.ne']
    linear_combination N
  have B:((c/t-l)^2+(s/t)^2)=(uvDen l t-2*l*c*t)/t^2:=by
    unfold uvDen;field_simp [T.ne']
    linear_combination N
  have E:((c/t+l)^2+(s/t)^2)/((c/t-l)^2+(s/t)^2)=(1+uvArg l t c)/(1-uvArg l t c):=by
    rw [A,B]
    have M:uvDen l t-2*l*c*t≠0:=by
      have E':uvDen l t*(1-uvArg l t c)=uvDen l t-2*l*c*t:=by unfold uvArg;field_simp [D.ne']
      rw [←E'];positivity
    unfold uvArg
    field_simp [D.ne',T.ne',M]
  rw [E]
  ring

theorem normH_exact{q A l t c s:ℝ}(Q:0<q)(L:0<l)(T:0<t)(C:0<c)(S:0<s)(N:c^2+s^2=1):
    normH q A l t c s=1+alpha q A l*t^2+t^4*uvTail q A l t c:=by
  have U:=uvArg_pos L T C
  have V:0<uvDen l t:=by unfold uvDen;positivity
  unfold normH h1
  rw [uv_log_gap L T C S N]
  unfold uvTail oddRemainder
  generalize artanh (uvArg l t c)=z
  unfold alpha uvArg
  field_simp [T.ne',Q.ne',C.ne',L.ne',V.ne']
  unfold uvDen
  ring

theorem tail_limit{ι:Type*}{F:Filter ι}{t c:ι→ℝ}{c0 q A l:ℝ}
    (L:0<l)(T:Tendsto t F (𝓝 0))(C:Tendsto c F (𝓝 c0))
    (P:∀ᶠ i in F,0<t i∧0<c i):
    Tendsto (fun i↦uvTail q A l (t i) (c i)) F (𝓝 (alpha q A l*l^2/3*(4*c0^2-3))):=by
  have D:Tendsto (fun i↦uvDen l (t i)) F (𝓝 1):=by
    simpa [uvDen] using ((T.pow 2).const_mul (l^2)).const_add 1
  have U:Tendsto (fun i↦uvArg l (t i) (c i)) F (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa [uvArg,Pi.div_def] using (((C.const_mul (2*l)).mul T).div D one_ne_zero)
    · filter_upwards [P] with i I
      exact uvArg_pos L I.1 I.2
  have B:=odd_remainder_limit.comp U
  have E:=((tendsto_const_nhds (x:=alpha q A l)).div D one_ne_zero).mul
    (((((C.pow 2).const_mul (4*l^2)).div (D.pow 2) (by norm_num)).mul B).const_add (-l^2))
  simp only [div_one,one_pow] at E
  convert E using 1
  · funext i;simp only [uvTail,Function.comp_apply,Pi.div_apply]
  · congr 1;ring

theorem actual_h1_UV{ι:Type*}{F:Filter ι}{t c s:ι→ℝ}{c0 q A l:ℝ}
    (Q:0<q)(L:0<l)(T:Tendsto t F (𝓝 0))(C:Tendsto c F (𝓝 c0))
    (P:∀ᶠ i in F,0<t i∧0<c i∧0<s i∧(c i)^2+(s i)^2=1):
    Tendsto (fun i↦(normH q A l (t i) (c i) (s i)-1-alpha q A l*(t i)^2)/(t i)^4) F
      (𝓝 (alpha q A l*l^2/3*(4*c0^2-3))):=by
  apply (tail_limit (q:=q) (A:=A) L T C (P.mono (fun _ h↦⟨h.1,h.2.1⟩))).congr'
  filter_upwards [P] with i I
  rw [normH_exact Q L I.1 I.2.1 I.2.2.1 I.2.2.2]
  field_simp [I.1.ne'] <;> ring

#print axioms odd_remainder_limit
#print axioms normH_exact
#print axioms actual_h1_UV
end AdS5CFT4.Localization.BoundaryShape
