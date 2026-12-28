import AdS5CFT4.Localization.BoundaryShapeUV
/-! True product/reciprocal of the original two harmonic functions,
through the fourth power of inverse radius in a moving angular
coordinate. Keep all remainders as actual real functions, not an
unproved formal multiplication of asymptotic lists. -/
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryShape

def tailProduct(a b t e f:ℝ):ℝ:=a*b+e+f+t^2*(a*f+b*e)+t^4*e*f
def Y2(c:ℝ):ℝ:=2*c^2-1
def Mcoef(a b l k c:ℝ):ℝ:=a*b-(a*l^2+b*k^2)/3+2/3*(a*l^2-b*k^2)*Y2 c

theorem product_exact(q1 q2 A B l k t c s:ℝ):
    let a:=alpha q1 A l
    let b:=alpha q2 B k
    let e:=uvTail q1 A l t c
    let f:=uvTail q2 B k t s
    (1+a*t^2+t^4*e)*(1+b*t^2+t^4*f)=1+(a+b)*t^2+t^4*tailProduct a b t e f:=by
  dsimp;unfold tailProduct;ring

theorem shape_uv_exact{q1 q2 A B l k t c s:ℝ}
    (Q:0<q1)(R:0<q2)(L:0<l)(K:0<k)(A0:0≤A)(B0:0≤B)
    (T:0<t)(C:0<c)(S:0<s)(N:c^2+s^2=1):
    let a:=alpha q1 A l
    let b:=alpha q2 B k
    let E:=tailProduct a b t (uvTail q1 A l t c) (uvTail q2 B k t s)
    let P:=1+(a+b)*t^2+t^4*E
    0<P∧(shape q1 q2 A B l k (c/t) (s/t)-1+(a+b)*t^2)/t^4=
      ((a+b)^2-E+(a+b)*t^2*E)/P:=by
  let a:=alpha q1 A l
  let b:=alpha q2 B k
  let E:=tailProduct a b t (uvTail q1 A l t c) (uvTail q2 B k t s)
  let P:=1+(a+b)*t^2+t^4*E
  change 0<P∧(shape q1 q2 A B l k (c/t) (s/t)-1+(a+b)*t^2)/t^4=
      ((a+b)^2-E+(a+b)*t^2*E)/P
  have H:0<h1 q1 A l (c/t) (s/t):=(mul_pos Q (div_pos C T)).trans_le (h1_bound (div_pos C T) (div_pos S T) L A0)
  have G:0<h1 q2 B k (s/t) (c/t):=(mul_pos R (div_pos S T)).trans_le (h1_bound (div_pos S T) (div_pos C T) K B0)
  have V:normH q1 A l t c s*normH q2 B k t s c=P:=by
    rw [normH_exact Q L T C S N,normH_exact R K T S C (by linarith)]
    exact product_exact q1 q2 A B l k t c s
  have PP:0<P:=by
    rw [←V];unfold normH;positivity
  have W:shape q1 q2 A B l k (c/t) (s/t)=1/P:=by
    rw [←V]
    unfold shape normH
    rw [h2_swap]
    field_simp [Q.ne',R.ne',T.ne',C.ne',S.ne',H.ne',G.ne'] <;> ring
  refine ⟨PP,?_⟩
  rw [W]
  field_simp [T.ne',PP.ne']
  unfold P
  ring

theorem actual_shape_UV{ι:Type*}{F:Filter ι}{t c s:ι→ℝ}{c0 s0 q1 q2 A B l k:ℝ}
    (Q:0<q1)(R:0<q2)(L:0<l)(K:0<k)(A0:0≤A)(B0:0≤B)
    (T:Tendsto t F (𝓝 0))(C:Tendsto c F (𝓝 c0))(S:Tendsto s F (𝓝 s0))
    (N0:c0^2+s0^2=1)(P:∀ᶠ i in F,0<t i∧0<c i∧0<s i∧(c i)^2+(s i)^2=1):
    let a:=alpha q1 A l
    let b:=alpha q2 B k
    Tendsto (fun i↦(shape q1 q2 A B l k (c i/t i) (s i/t i)-1+(a+b)*(t i)^2)/(t i)^4) F
      (𝓝 ((a+b)^2-Mcoef a b l k c0)):=by
  let a:=alpha q1 A l
  let b:=alpha q2 B k
  change Tendsto (fun i↦(shape q1 q2 A B l k (c i/t i) (s i/t i)-1+(a+b)*(t i)^2)/(t i)^4) F
      (𝓝 ((a+b)^2-Mcoef a b l k c0))
  have H:=tail_limit (q:=q1) (A:=A) L T C (P.mono (fun _ h↦⟨h.1,h.2.1⟩))
  have G:=tail_limit (q:=q2) (A:=B) K T S (P.mono (fun _ h↦⟨h.1,h.2.2.1⟩))
  change Tendsto _ _ (𝓝 (a*l^2/3*(4*c0^2-3))) at H
  change Tendsto _ _ (𝓝 (b*k^2/3*(4*s0^2-3))) at G
  have E:Tendsto (fun i↦tailProduct a b (t i) (uvTail q1 A l (t i) (c i)) (uvTail q2 B k (t i) (s i))) F
      (𝓝 (Mcoef a b l k c0)):=by
    have Z:=((H.const_add (a*b)).add G).add ((T.pow 2).mul ((G.const_mul a).add (H.const_mul b)))
    have V:=Z.add ((T.pow 4).mul (H.mul G))
    simp at V
    convert V using 1
    · funext i;unfold tailProduct;ring
    · unfold Mcoef Y2
      congr 1
      linear_combination (-(4/3)*b*k^2)*N0
  have D:Tendsto (fun i↦1+(a+b)*(t i)^2+(t i)^4*tailProduct a b (t i) (uvTail q1 A l (t i) (c i)) (uvTail q2 B k (t i) (s i))) F (𝓝 1):=by
    simpa using (((T.pow 2).const_mul (a+b)).const_add 1).add ((T.pow 4).mul E)
  have J:=((E.const_sub ((a+b)^2)).add (((T.pow 2).const_mul (a+b)).mul E)).div D one_ne_zero
  simp only [zero_pow (by decide: (2:ℕ)≠0),mul_zero,zero_mul,add_zero,div_one] at J
  apply J.congr'
  filter_upwards [P] with i I
  simp only [Pi.div_apply]
  exact (shape_uv_exact Q R L K A0 B0 I.1 I.2.1 I.2.2.1 I.2.2.2).2.symm
#print axioms shape_uv_exact
#print axioms actual_shape_UV
end AdS5CFT4.Localization.BoundaryShape
