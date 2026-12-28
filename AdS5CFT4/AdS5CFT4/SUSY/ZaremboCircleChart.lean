import AdS5CFT4.SUSY.ZaremboChart
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Selected circular Zarembo string disk of 0604058 Eq.4.22,
with a consistent orientation of the tangent scalar and u=z/ρ.
The explicit regular chart 0<u<1 is enough for the true classical
cutoff area; no arbitrary boundary-loop spanning existence. -/
noncomputable section
open BigOperators Real
namespace AdS5CFT4.SUSY.ZaremboCalibration.CircleDisk
def plane(a b:ℝ):X4:=fun j=>if j=0 then a else if j=1 then b else 0
def er(t:ℝ):X4:=plane (cos t) (sin t)
def et(t:ℝ):X4:=plane (-sin t) (cos t)
def U(R ρ:ℝ):U2:=fun i=>if i=0 then R^2/ρ else 0
def f(u:ℝ):ℝ:=1-u^2
def root(u:ℝ):ℝ:=√(f u)
def r(ρ u:ℝ):ℝ:=ρ*root u
def q(R ρ u:ℝ):ℝ:=R^2/ρ*root u/u
def rp(ρ u:ℝ):ℝ:= -ρ*u/root u
def qp(R ρ u:ℝ):ℝ:= -R^2/(ρ*root u*u^2)
def circle(R ρ:ℝ):Chart:=fun u t=>(r ρ u • er t,q R ρ u • et t,U R ρ)
def A(R ρ u:ℝ):ℝ:=R^2/(ρ^2*u^2)

lemma fpos{u:ℝ}(hu:0<u)(h1:u<1):0<f u:=by unfold f; nlinarith
lemma root_pos{u:ℝ}(hu:0<u)(h1:u<1):0<root u:=Real.sqrt_pos.2 (fpos hu h1)
lemma root_sq{u:ℝ}(hu:0<u)(h1:u<1):root u^2=f u:=Real.sq_sqrt (fpos hu h1).le
lemma dot_plane(a b c d:ℝ):dot (plane a b) (plane c d)=a*c+b*d:=by
 simp [dot,plane,Fin.sum_univ_four]
lemma er_norm(t:ℝ):dot (er t) (er t)=1:=by
 rw [er,dot_plane]
 nlinarith [Real.sin_sq_add_cos_sq t]
lemma et_norm(t:ℝ):dot (et t) (et t)=1:=by
 rw [et,dot_plane]
 nlinarith [Real.sin_sq_add_cos_sq t]
lemma er_et(t:ℝ):dot (er t) (et t)=0:=by
 rw [er,et,dot_plane];ring
lemma U_norm(R ρ:ℝ):dot (U R ρ) (U R ρ)=(R^2/ρ)^2:=by
 simp [dot,U,Fin.sum_univ_two,pow_two]
lemma er_jet(t:ℝ)(j:Fin 4):HasDerivAt (fun x=>er x j) (et t j) t:=by
 fin_cases j
 · simpa [er,et,plane] using Real.hasDerivAt_cos t
 · simpa [er,et,plane] using Real.hasDerivAt_sin t
 · simpa [er,et,plane] using hasDerivAt_const t (0:ℝ)
 · simpa [er,et,plane] using hasDerivAt_const t (0:ℝ)
lemma et_jet(t:ℝ)(j:Fin 4):HasDerivAt (fun x=>et x j) (-er t j) t:=by
 fin_cases j
 · simpa [er,et,plane] using (Real.hasDerivAt_sin t).fun_neg
 · simpa [er,et,plane] using Real.hasDerivAt_cos t
 · simpa [er,et,plane] using hasDerivAt_const t (0:ℝ)
 · simpa [er,et,plane] using hasDerivAt_const t (0:ℝ)
lemma f_jet(u:ℝ):HasDerivAt f (-2*u) u:=by
 change HasDerivAt (fun x:ℝ=>1-x^2) (-2*u) u
 convert (hasDerivAt_const u (1:ℝ)).fun_sub (hasDerivAt_pow 2 u) using 1
 norm_num
 <;>ring
lemma root_jet{u:ℝ}(hu:0<u)(h1:u<1):HasDerivAt root (-u/root u) u:=by
 have H:=(f_jet u).sqrt (ne_of_gt (fpos hu h1))
 convert H using 1
 · rfl
 · change -u/root u=(-2*u)/(2*root u)
   field_simp [(root_pos hu h1).ne']
   <;>ring
lemma r_jet(ρ:ℝ){u:ℝ}(hu:0<u)(h1:u<1):HasDerivAt (r ρ) (rp ρ u) u:=by
 convert (hasDerivAt_const u ρ).mul (root_jet hu h1) using 1
 · rfl
 · unfold rp;ring
lemma q_jet(R ρ:ℝ)(hρ:ρ≠0){u:ℝ}(hu:0<u)(h1:u<1):HasDerivAt (q R ρ) (qp R ρ u) u:=by
 have H:=((hasDerivAt_const u (R^2/ρ)).mul (root_jet hu h1)).div (hasDerivAt_id u) hu.ne'
 convert H using 1
 · rfl
 · have E:=root_sq hu h1
   unfold qp
   simp only [id_eq,zero_mul,zero_add,mul_one,Pi.mul_apply,Pi.div_apply]
   field_simp [hρ,(root_pos hu h1).ne',hu.ne'] <;>try ring
   all_goals
     unfold f at E
     linear_combination (R^2)*E
theorem t1_read(R ρ:ℝ)(hρ:ρ≠0){u:ℝ}(hu:0<u)(h1:u<1)(t:ℝ):
 t1 (circle R ρ) u t=(rp ρ u • er t,qp R ρ u • et t,0):=by
 apply Prod.ext
 · funext j
   exact ((r_jet ρ hu h1).mul_const (er t j)).deriv
 · apply Prod.ext
   · funext j
     exact ((q_jet R ρ hρ hu h1).mul_const (et t j)).deriv
   · funext j
     exact (hasDerivAt_const u (U R ρ j)).deriv
theorem t2_read(R ρ u t:ℝ):
 t2 (circle R ρ) u t=(r ρ u • et t,(-q R ρ u) • er t,0):=by
 apply Prod.ext
 · funext j
   exact ((er_jet t j).const_mul (r ρ u)).deriv
 · apply Prod.ext
   · funext j
     change deriv (fun b=>q R ρ u*et b j) t= -q R ρ u*er t j
     rw [((et_jet t j).const_mul (q R ρ u)).deriv]
     ring
   · funext j
     exact (hasDerivAt_const t (U R ρ j)).deriv
lemma actual_warp{R ρ u:ℝ}(hR:0<R)(hρ:0<ρ)(hu:0<u)(h1:u<1)(t:ℝ):
 coef R (circle R ρ) u t=A R ρ u:=by
 simp only [coef,warp,circle,dot_smul,dot_smul_right,et_norm,U_norm,A,q]
 field_simp [hR.ne',hρ.ne',hu.ne'] <;>try ring
 have E:=root_sq hu h1
 unfold f at E
 linear_combination E
lemma Apos{R ρ u:ℝ}(hR:0<R)(hρ:0<ρ)(hu:0<u):0<A R ρ u:=by
 unfold A;positivity
theorem pseudo_circle{R ρ u:ℝ}(hR:0<R)(hρ:0<ρ)(hu:0<u)(h1:u<1)(t:ℝ):
 f u • t1 (circle R ρ) u t=J (coef R (circle R ρ) u t) (t2 (circle R ρ) u t):=by
 rw [actual_warp hR hρ hu h1,t1_read R ρ hρ.ne' hu h1,t2_read]
 apply Prod.ext
 · change f u • (rp ρ u • er t)=(A R ρ u)⁻¹ • ((-q R ρ u) • er t)
   rw [smul_smul,smul_smul]
   congr 1
   unfold rp A q
   rw [←root_sq hu h1]
   field_simp [hR.ne',hρ.ne',hu.ne',(root_pos hu h1).ne']
   <;>ring
 · apply Prod.ext
   · change f u • (qp R ρ u • et t)=(-A R ρ u) • (r ρ u • et t)
     rw [smul_smul,smul_smul]
     congr 1
     unfold qp A r
     rw [←root_sq hu h1]
     field_simp [hR.ne',hρ.ne',hu.ne',(root_pos hu h1).ne']
     <;>ring
   · change f u • (0:U2)=0; exact smul_zero _
#print axioms actual_warp
#print axioms pseudo_circle
end AdS5CFT4.SUSY.ZaremboCalibration.CircleDisk
