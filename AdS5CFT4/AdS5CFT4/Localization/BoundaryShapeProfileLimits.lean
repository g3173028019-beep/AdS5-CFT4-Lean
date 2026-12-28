import AdS5CFT4.Localization.BoundaryShapeHarmonic
/-! True interior-to-origin and asymptotic boundary limits of the
selected linear shape profile. Rewrite logarithmic gaps as log(1+w)
with positive w, then use actual slope at w=0 and a uniform bound.
This retains the true two-coordinate filters, not only a fixed ray. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryShape

def denPole(l x y:ℝ):ℝ:=(x-l)^2+y^2
def ratioPole(l x y:ℝ):ℝ:=4*l*x/denPole l x y
theorem normalized_gap{x y l:ℝ}(X:0<x)(Y:0<y)(L:0<l):
    logPole (x+l) y-logPole (x-l) y=log (1+ratioPole l x y):=by
  have P:0<denPole l x y:=by unfold denPole;positivity
  unfold logPole ratioPole
  rw [←log_div (by positivity) (by unfold denPole at P;positivity)]
  congr 1
  unfold denPole
  field_simp [show (x-l)^2+y^2≠0 by positivity]
  ring
theorem log_slope:Tendsto (fun z:ℝ↦log (1+z)/z) (𝓝[>] 0) (𝓝 1):=by
  have D:HasDerivAt (fun z:ℝ↦log (1+z)) 1 0:=by
    convert (((hasDerivAt_id' (0:ℝ)).const_add 1).log (by norm_num)) using 1
    · norm_num
  simpa only [smul_eq_mul,add_zero,zero_add,log_one,sub_zero,inv_mul_eq_div] using D.tendsto_slope_zero_right

theorem h1_axis{ι:Type*}{F:Filter ι}{x y:ι→ℝ}{y0 l:ℝ}(L:0<l)
    (X:Tendsto x F (𝓝 0))(Y:Tendsto y F (𝓝 y0))(P:∀ᶠ i in F,0<x i∧0<y i)(q A:ℝ):
    Tendsto (fun i↦h1 q A l (x i) (y i)/x i) F (𝓝 (q+4*A*l/(l^2+y0^2))):=by
  have C:0<l^2+y0^2:=by positivity
  have D:Tendsto (fun i↦denPole l (x i) (y i)) F (𝓝 (l^2+y0^2)):=by
    simpa [denPole] using (((X.sub_const l).pow 2).add (Y.pow 2))
  have E:Tendsto (fun i↦ratioPole l (x i) (y i)) F (𝓝 0):=by
    simpa [ratioPole,mul_zero,zero_div,Pi.div_def] using (X.const_mul (4*l)).div D C.ne'
  have G:Tendsto (fun i↦ratioPole l (x i) (y i)) F (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨E,?_⟩
    filter_upwards [P] with i I
    change 0<ratioPole l (x i) (y i)
    unfold ratioPole denPole
    have X0:=I.1;have Y0:=I.2;positivity
  have T:=(log_slope.comp G).mul ((tendsto_const_nhds (x:=(4*A*l))).div D C.ne')
  have V:=T.const_add q
  simp only [one_mul] at V
  apply V.congr'
  filter_upwards [P] with i I
  simp only [Function.comp_apply,Pi.div_apply]
  have D0:0 < denPole l (x i) (y i):=by unfold denPole;have:=I.2;positivity
  unfold h1
  rw [normalized_gap I.1 I.2 L]
  unfold ratioPole
  generalize log (1+4*l*x i/denPole l (x i) (y i))=z
  field_simp [I.1.ne',L.ne',D0.ne'] <;> ring

theorem shape_origin{ι:Type*}{F:Filter ι}{x y:ι→ℝ}
    (X:Tendsto x F (𝓝 0))(Y:Tendsto y F (𝓝 0))(P:∀ᶠ i in F,0<x i∧0<y i)
    {q1 q2 A B l k:ℝ}(Q:0<q1)(R:0<q2)(A0:0≤A)(B0:0≤B)(L:0<l)(K:0<k):
    Tendsto (fun i↦shape q1 q2 A B l k (x i) (y i)) F
      (𝓝 (q1*q2/((q1+4*A*l/l^2)*(q2+4*B*k/k^2)))):=by
  have T:=h1_axis L X Y P q1 A
  have U:=h1_axis K Y X (P.mono (fun _ h↦⟨h.2,h.1⟩)) q2 B
  simp only [zero_pow (by decide : (2:ℕ)≠0),add_zero] at T U
  have D:0<(q1+4*A*l/l^2)*(q2+4*B*k/k^2):=by positivity
  apply ((tendsto_const_nhds (x:=q1*q2)).div (T.mul U) D.ne').congr'
  filter_upwards [P] with i I
  have E:0<h1 q1 A l (x i) (y i):=(mul_pos Q I.1).trans_le (h1_bound I.1 I.2 L A0)
  have G:0<h1 q2 B k (y i) (x i):=(mul_pos R I.2).trans_le (h1_bound I.2 I.1 K B0)
  simp only [Pi.div_apply]
  unfold shape;rw [h2_swap]
  field_simp [I.1.ne',I.2.ne',E.ne',G.ne'] <;> ring

theorem h1_far{ι:Type*}{F:Filter ι}{x y:ι→ℝ}{l A:ℝ}(L:0<l)(A0:0≤A)
    (T:Tendsto (fun i↦(x i)^2+(y i)^2) F atTop)(P:∀ᶠ i in F,0<x i∧0<y i)(q:ℝ):
    Tendsto (fun i↦h1 q A l (x i) (y i)/x i) F (𝓝 q):=by
  have D:Tendsto (fun i↦denPole l (x i) (y i)) F atTop:=by
    apply tendsto_atTop_mono (f:=fun i↦((x i)^2+(y i)^2)/2+(-(l^2))) (fun i↦by unfold denPole;nlinarith [sq_nonneg (x i-2*l)])
    exact tendsto_atTop_add_const_right F (-(l^2)) (T.atTop_div_const (by norm_num : (0:ℝ)<2))
  have E:Tendsto (fun i↦q+4*A*l/denPole l (x i) (y i)) F (𝓝 q):=by
    simpa [div_eq_mul_inv] using (((tendsto_inv_atTop_zero.comp D).const_mul (4*A*l)).const_add q)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds E
  · filter_upwards [P] with i I
    exact (le_div_iff₀ I.1).mpr (h1_bound I.1 I.2 L A0)
  · filter_upwards [P] with i I
    have D0:0<denPole l (x i) (y i):=by unfold denPole;have:=I.2;positivity
    have Z:0<ratioPole l (x i) (y i):=by unfold ratioPole;have:=I.1;positivity
    have H:log (1+ratioPole l (x i) (y i))≤ratioPole l (x i) (y i):=by
      have P:=log_le_sub_one_of_pos (show 0<1+ratioPole l (x i) (y i) by positivity)
      linarith
    apply (div_le_iff₀ I.1).mpr
    unfold h1;rw [normalized_gap I.1 I.2 L]
    unfold ratioPole at H ⊢
    have M:=mul_le_mul_of_nonneg_left H A0
    nlinarith only [M,show 4*A*l/denPole l (x i) (y i)*x i=A*(4*l*x i/denPole l (x i) (y i)) by ring]
theorem shape_far{ι:Type*}{F:Filter ι}{x y:ι→ℝ}
    (T:Tendsto (fun i↦(x i)^2+(y i)^2) F atTop)(P:∀ᶠ i in F,0<x i∧0<y i)
    {q1 q2 A B l k:ℝ}(Q:0<q1)(R:0<q2)(A0:0≤A)(B0:0≤B)(L:0<l)(K:0<k):
    Tendsto (fun i↦shape q1 q2 A B l k (x i) (y i)) F (𝓝 1):=by
  have S:=h1_far L A0 T P q1
  have U:=h1_far K B0 (show Tendsto (fun i↦(y i)^2+(x i)^2) F atTop by simpa [add_comm] using T) (P.mono (fun _ h↦⟨h.2,h.1⟩)) q2
  have H:= (tendsto_const_nhds (x:=q1*q2)).div (S.mul U) (mul_ne_zero Q.ne' R.ne')
  rw [div_self (mul_ne_zero Q.ne' R.ne')] at H
  apply H.congr'
  filter_upwards [P] with i I
  have E:0<h1 q1 A l (x i) (y i):=(mul_pos Q I.1).trans_le (h1_bound I.1 I.2 L A0)
  have G:0<h1 q2 B k (y i) (x i):=(mul_pos R I.2).trans_le (h1_bound I.2 I.1 K B0)
  simp only [Pi.div_apply]
  unfold shape;rw [h2_swap]
  field_simp [I.1.ne',I.2.ne',E.ne',G.ne'] <;> ring
#print axioms h1_axis
#print axioms shape_origin
#print axioms shape_far
end AdS5CFT4.Localization.BoundaryShape
