import AdS5CFT4.Localization.BoundaryShapeProfileLimits
/-! True D5/NS5 pole limits and direct nested-coordinate derivative
binding for the selected interior separated shape solution. The
arbitrary input filter approaches a genuine pole through the open
positive quadrant; no assumption of fixed approach angle. -/
noncomputable section
open Real Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.BoundaryShape

theorem actual_h1_laplace{x y:ℝ}(Y:0<y)(q A l:ℝ):
    deriv (fun x↦deriv (fun u↦h1 q A l u y) x) x+
    deriv (fun y↦deriv (h1 q A l x) y) y=0:=by
  have E: (fun x↦deriv (fun u↦h1 q A l u y) x)=fun x↦h1Dx q A l x y:=by
    funext x;exact (h1_dx Y q A l x).deriv
  have F:(fun y↦deriv (h1 q A l x) y)=ᶠ[𝓝 y] h1Dy A l x:=by
    filter_upwards [lt_mem_nhds Y] with z Z
    exact (h1_dy Z q A l x).deriv
  rw [E,F.deriv_eq];exact h1_harmonic Y q A l x
theorem actual_h2_laplace{x y:ℝ}(X:0<x)(q B k:ℝ):
    deriv (fun x↦deriv (fun u↦h2 q B k u y) x) x+
    deriv (fun y↦deriv (h2 q B k x) y) y=0:=by
  have E:(fun x↦deriv (fun u↦h2 q B k u y) x)=ᶠ[𝓝 x] (fun x↦h2Dx B k x y):=by
    filter_upwards [lt_mem_nhds X] with z Z
    exact (h2_dx Z q B k y).deriv
  have F:(fun y↦deriv (h2 q B k x) y)=fun y↦h2Dy q B k x y:=by
    funext y;exact (h2_dy X q B k y).deriv
  rw [E.deriv_eq,F];exact h2_harmonic X q B k y
theorem actual_shape_laplace{x y q1 q2 A B l k:ℝ}(X:0<x)(Y:0<y)
    (Q:0<q1)(R:0<q2)(A0:0≤A)(B0:0≤B)(L:0<l)(K:0<k):
    let f:=fun x y↦h1 q1 A l x y*h2 q2 B k x y*shape q1 q2 A B l k x y
    deriv (fun x↦deriv (fun z↦f z y) x) x+
    deriv (fun y↦deriv (f x) y) y=0:=by
  let f:=fun x y↦h1 q1 A l x y*h2 q2 B k x y*shape q1 q2 A B l k x y
  change deriv (fun x↦deriv (fun z↦f z y) x) x+
    deriv (fun y↦deriv (f x) y) y=0
  have E:(fun z↦f z y)=ᶠ[𝓝 x] (fun z↦numerator q1 q2 z y):=by
    filter_upwards [lt_mem_nhds X] with z Z
    exact shape_equation Z Y Q R A0 B0 L K
  have G:f x=ᶠ[𝓝 y] numerator q1 q2 x:=by
    filter_upwards [lt_mem_nhds Y] with z Z
    exact shape_equation X Z Q R A0 B0 L K
  rw [E.deriv.deriv_eq,G.deriv.deriv_eq]
  exact numerator_harmonic q1 q2 x y

theorem h1_pole_diverges {ι:Type*}{F:Filter ι}{x y:ι→ℝ}{l A:ℝ}
    (L:0<l)(A0:0<A)(X:Tendsto x F (𝓝 l))(Y:Tendsto y F (𝓝 0))
    (P:∀ᶠ i in F,0<x i∧0<y i)(q:ℝ):
    Tendsto (fun i↦h1 q A l (x i) (y i)) F atTop:=by
  have E:Tendsto (fun i↦(x i-l)^2+(y i)^2) F (𝓝 0):=by
    simpa using ((X.sub_const l).pow 2).add (Y.pow 2)
  have E':Tendsto (fun i↦(x i-l)^2+(y i)^2) F (𝓝[>] 0):=by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨E,?_⟩
    filter_upwards [P] with i I
    change 0<(x i-l)^2+(y i)^2
    have:=I.2;positivity
  have H':Tendsto (fun i↦log ((x i-l)^2+(y i)^2)) F atBot:=tendsto_log_nhdsGT_zero.comp E'
  have T:Tendsto (fun i↦log ((x i+l)^2+(y i)^2)) F (𝓝 (log ((l+l)^2))):=by
    have W:0<(l+l)^2:=by positivity
    exact (show ContinuousAt log ((l+l)^2) from (continuousAt_log W.ne')).tendsto.comp
      (by simpa using ((X.add_const l).pow 2).add (Y.pow 2))
  have S:=tendsto_neg_atBot_atTop.comp H'
  have G:=T.add_atTop S
  have Z:=G.const_mul_atTop A0
  have R:=(X.const_mul q).add_atTop Z
  apply R.congr'
  filter_upwards with i
  simp only [Function.comp_apply,h1,logPole,sub_eq_add_neg]

theorem shape_at_D5_pole {ι:Type*}{F:Filter ι}{x y:ι→ℝ}
    {q1 q2 A B l k:ℝ}(Q:0<q1)(R:0<q2)(A0:0<A)(B0:0≤B)(L:0<l)(K:0<k)
    (X:Tendsto x F (𝓝 l))(Y:Tendsto y F (𝓝 0))(P:∀ᶠ i in F,0<x i∧0<y i):
    Tendsto (fun i↦shape q1 q2 A B l k (x i) (y i)) F (𝓝 0):=by
  have T:=(X.const_mul q1).div_atTop (h1_pole_diverges L A0 X Y P q1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds T ?_ ?_
  · filter_upwards [P] with i I
    exact (shape_pos_bound I.1 I.2 Q R A0.le B0 L K).1.le
  · filter_upwards [P] with i I
    have H:0<h1 q1 A l (x i) (y i):=(mul_pos Q I.1).trans_le (h1_bound I.1 I.2 L A0.le)
    have E:0<h2 q2 B k (x i) (y i):=(mul_pos R I.2).trans_le (h2_bound I.1 I.2 K B0)
    unfold shape
    apply (div_le_div_iff₀ (mul_pos H E) H).mpr
    have U:=mul_le_mul_of_nonneg_left (h2_bound (q:=q2) I.1 I.2 K B0) (show 0≤q1*x i*h1 q1 A l (x i) (y i) by have:=I.1;positivity)
    nlinarith only [U]

theorem shape_at_NS5_pole {ι:Type*}{F:Filter ι}{x y:ι→ℝ}
    {q1 q2 A B l k:ℝ}(Q:0<q1)(R:0<q2)(A0:0≤A)(B0:0<B)(L:0<l)(K:0<k)
    (X:Tendsto x F (𝓝 0))(Y:Tendsto y F (𝓝 k))(P:∀ᶠ i in F,0<x i∧0<y i):
    Tendsto (fun i↦shape q1 q2 A B l k (x i) (y i)) F (𝓝 0):=by
  have S:=shape_at_D5_pole R Q B0 A0 K L Y X (P.mono (fun _ h↦⟨h.2,h.1⟩))
  apply S.congr'
  filter_upwards with i
  unfold shape
  rw [h2_swap,h2_swap]
  ring

theorem h1_at_regular_axis{ι:Type*}{F:Filter ι}{x y:ι→ℝ}{x0 l:ℝ}
    (X:Tendsto x F (𝓝 x0))(Y:Tendsto y F (𝓝 0))
    (L:0<l)(X0:0<x0)(E:x0≠l)(q A:ℝ):
    Tendsto (fun i↦h1 q A l (x i) (y i)) F (𝓝 (h1 q A l x0 0)):=by
  have P:0<(x0+l)^2:=by positivity
  have M:0<(x0-l)^2:=sq_pos_of_ne_zero (sub_ne_zero.mpr E)
  have S:Tendsto (fun i↦logPole (x i+l) (y i)) F (𝓝 (logPole (x0+l) 0)):=by
    unfold logPole
    simpa [Function.comp_def] using (continuousAt_log P.ne').tendsto.comp (by simpa using ((X.add_const l).pow 2).add (Y.pow 2))
  have T:Tendsto (fun i↦logPole (x i-l) (y i)) F (𝓝 (logPole (x0-l) 0)):=by
    unfold logPole
    simpa [Function.comp_def] using (continuousAt_log M.ne').tendsto.comp (by simpa using ((X.sub_const l).pow 2).add (Y.pow 2))
  exact (X.const_mul q).add ((S.sub T).const_mul A)

theorem shape_at_regular_axis{ι:Type*}{F:Filter ι}{x y:ι→ℝ}{y0 q1 q2 A B l k:ℝ}
    (Q:0<q1)(R:0<q2)(A0:0≤A)(B0:0≤B)(L:0<l)(K:0<k)
    (V:0<y0)(E:y0≠k)(X:Tendsto x F (𝓝 0))(Y:Tendsto y F (𝓝 y0))
    (P:∀ᶠ i in F,0<x i∧0<y i):
    Tendsto (fun i↦shape q1 q2 A B l k (x i) (y i)) F
      (𝓝 (q1*q2*y0/((q1+4*A*l/(l^2+y0^2))*h1 q2 B k y0 0))):=by
  have S:=h1_axis L X Y P q1 A
  have T:=h1_at_regular_axis Y X K V E q2 B
  have F':0<h1 q2 B k y0 0:=by
    unfold h1
    apply add_pos_of_pos_of_nonneg (mul_pos R V)
    apply mul_nonneg B0
    apply sub_nonneg.mpr
    unfold logPole
    apply (log_le_log (by simp;exact sq_pos_of_ne_zero (sub_ne_zero.mpr E)))
    nlinarith [mul_pos V K]
  have Z:0<(q1+4*A*l/(l^2+y0^2))*h1 q2 B k y0 0:=by positivity
  apply ((Y.const_mul (q1*q2)).div (S.mul T) Z.ne').congr'
  filter_upwards [P] with i I
  simp only [Pi.div_apply]
  have H:0<h1 q1 A l (x i) (y i):=(mul_pos Q I.1).trans_le (h1_bound I.1 I.2 L A0)
  have G:0<h1 q2 B k (y i) (x i):=(mul_pos R I.2).trans_le (h1_bound I.2 I.1 K B0)
  unfold shape;rw [h2_swap]
  field_simp [I.1.ne',H.ne',G.ne'] <;> ring

#print axioms actual_h1_laplace
#print axioms actual_h2_laplace
#print axioms actual_shape_laplace
#print axioms shape_at_D5_pole
#print axioms shape_at_NS5_pole
#print axioms shape_at_regular_axis
end AdS5CFT4.Localization.BoundaryShape
