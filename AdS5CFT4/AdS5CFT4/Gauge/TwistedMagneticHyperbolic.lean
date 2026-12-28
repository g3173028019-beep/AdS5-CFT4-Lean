import AdS5CFT4.Gauge.MagneticBTZGeometry
/-! Genuine hyperbolic surface geometry for the magnetic wrapped D3
near-horizon sector. The surface has curvature −1/W and its spin
connection curvature has the correct orientation. No use of a flat
transverse plane as a substitute for the topological twist. -/
noncomputable section
namespace AdS5CFT4.Gauge.TwistedMagnetic
open Matrix Real Filter Set
open scoped BigOperators Topology
abbrev P:=Fin 2
def hg (W y:ℝ)(i j:P):ℝ:=if i=j then W/y^2 else 0
def hi (W y:ℝ)(i j:P):ℝ:=if i=j then y^2/W else 0
def dy (i:P)(F:ℝ→ℝ)(y:ℝ):ℝ:=if i=1 then deriv F y else 0
def hC (W y:ℝ)(k i j:P):ℝ:=∑q:P,hi W y k q/2*
    (dy i (fun t=>hg W t q j) y+dy j (fun t=>hg W t q i) y-dy q (fun t=>hg W t i j) y)
def hRic (W y:ℝ)(i j:P):ℝ:=∑k:P,(dy k (fun t=>hC W t k i j) y-dy j (fun t=>hC W t k i k) y+
    ∑l:P,(hC W y k k l*hC W y l i j-hC W y k j l*hC W y l k i))
def sym (y:ℝ)(k:P):Matrix P P ℝ:=![!![0,-1/y;-1/y,0],!![1/y,0;0,-1/y]] k
def symD (y:ℝ)(k:P):Matrix P P ℝ:=![!![0,1/y^2;1/y^2,0],!![-1/y^2,0;0,1/y^2]] k
theorem inverse_hyperbolic {W y:ℝ}(hW:0<W)(hy:0<y)(i j:P):
    ∑k:P,hi W y i k*hg W y k j=if i=j then 1 else 0:=by
  fin_cases i <;>fin_cases j <;> norm_num [hi,hg,Fin.sum_univ_two] <;>field_simp [hW.ne',hy.ne']
theorem metric_jet (W:ℝ){y:ℝ}(hy:0<y):
    HasDerivAt (fun t:ℝ=>W/t^2) (-2*W/y^3) y:=by
  apply ((hasDerivAt_const y W).fun_div ((hasDerivAt_id' y).pow 2) (pow_ne_zero _ hy.ne')).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hy.ne'] <;>ring
theorem actual_connection {W y:ℝ}(hW:0<W)(hy:0<y)(k i j:P):hC W y k i j=sym y k i j:=by
  fin_cases k <;>fin_cases i <;>fin_cases j <;>
    norm_num [hC,hi,hg,dy,sym,Fin.sum_univ_two,(metric_jet W hy).deriv] <;>
    field_simp [hW.ne',hy.ne'] <;>ring
theorem inverse_jet {y:ℝ}(hy:0<y):HasDerivAt (fun t:ℝ=>1/t) (-1/y^2) y:=by
  simpa [div_eq_mul_inv] using (hasDerivAt_inv hy.ne')
theorem actual_connection_jet {W y:ℝ}(hW:0<W)(hy:0<y)(k i j:P):
    HasDerivAt (fun t=>hC W t k i j) (symD y k i j) y:=by
  have E:(fun t=>hC W t k i j)=ᶠ[𝓝 y](fun t=>sym t k i j):=
    (eventually_gt_nhds hy).mono (fun t tpos=>actual_connection hW tpos k i j)
  apply HasDerivAt.congr_of_eventuallyEq _ E
  have I:HasDerivAt (fun t:ℝ=>t⁻¹) (-1/y^2) y:=by simpa only [one_div] using inverse_jet hy
  have IN:HasDerivAt (fun t:ℝ=> -1/t) (y^2)⁻¹ y:=by
    convert I.neg using 1 <;>first | funext t;simp [neg_div,one_div] | simp [neg_div,one_div]
  fin_cases k <;>fin_cases i <;>fin_cases j <;>norm_num [sym,symD] <;>
    first | exact I | exact IN | exact hasDerivAt_const y (0:ℝ)
theorem actual_curvature {W y:ℝ}(hW:0<W)(hy:0<y)(i j:P):
    hRic W y i j= -1/W*hg W y i j:=by
  unfold hRic dy
  simp_rw [(actual_connection_jet hW hy _ _ _).deriv,actual_connection hW hy]
  fin_cases i <;>fin_cases j <;> norm_num [Fin.sum_univ_two,sym,symD,hg] <;>
    field_simp [hW.ne',hy.ne'] <;>ring

/-- e^0=√W dx/y, e^1=√W dy/y and ω^0_1=−dx/y. -/
def coframe (W y:ℝ)(a i:P):ℝ:=if a=i then sqrt W/y else 0
def omega (y:ℝ)(i:P):ℝ:=if i=0 then -1/y else 0
def eps (i j:P):ℝ:=(!![0,1;-1,0]:Matrix P P ℝ) i j
theorem true_frame_metric {W y:ℝ}(hW:0<W)(hy:0<y)(i j:P):
    ∑a:P,coframe W y a i*coframe W y a j=hg W y i j:=by
  fin_cases i <;>fin_cases j <;>norm_num [Fin.sum_univ_two,coframe,hg] <;>
    field_simp [hy.ne'] <;> nlinarith [Real.sq_sqrt hW.le]
def frameCartan (W y:ℝ)(a i j:P):ℝ:=
    dy i (fun t=>coframe W t a j) y-dy j (fun t=>coframe W t a i) y+
      ∑b:P,eps a b*(omega y i*coframe W y b j-omega y j*coframe W y b i)
theorem frame_torsion_zero {W y:ℝ}(hy:0<y)(a i j:P):frameCartan W y a i j=0:=by
  have D:HasDerivAt (fun t:ℝ=>sqrt W/t) (-sqrt W/y^2) y:=by
    convert (inverse_jet hy).const_mul (sqrt W) using 1 <;>first | funext t;ring | ring
  fin_cases a <;>fin_cases i <;>fin_cases j <;>norm_num [frameCartan,coframe,omega,eps,dy,Fin.sum_univ_two,D.deriv] <;>
    field_simp [hy.ne'] <;>ring
theorem spin_curvature {y:ℝ}(hy:0<y)(i j:P):
    dy i (fun t=>omega t j) y-dy j (fun t=>omega t i) y= -eps i j/y^2:=by
  have D:HasDerivAt (fun t:ℝ=> -1/t) (1/y^2) y:=by
    convert (inverse_jet hy).neg using 1 <;>first | funext t;simp [Pi.neg_apply];ring | ring
  fin_cases i <;>fin_cases j <;>norm_num [dy,omega,eps,D.deriv]
  <;>ring
#print axioms actual_curvature
#print axioms inverse_hyperbolic
#print axioms true_frame_metric
#print axioms frame_torsion_zero
#print axioms spin_curvature
end AdS5CFT4.Gauge.TwistedMagnetic
