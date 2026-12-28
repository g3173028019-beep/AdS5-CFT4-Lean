import AdS5CFT4.Moduli.D3BornInfeldGeometry
/-! Actual electric derivative of the DBI determinant branch and
strictly positive directional Hessian. The normalizations here are
dimensionless local fields; the physical D3 tension is positive overall. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Real Filter Set
open scoped Topology

def lagrangian(e b:Vec):ℝ:=1-sqrt (radicand e b)
def electricNumerator(e b:Vec):Vec:=fun i=>e i+dot e b*b i
def displacement(e b:Vec):Vec:=fun i=>electricNumerator e b i/sqrt (radicand e b)
def path(e v:Vec)(t:ℝ):Vec:=fun i=>e i+t*v i
def lineQuadratic(v b:Vec):ℝ:=sq v+(dot v b)^2
def linePolynomial(e b v:Vec)(t:ℝ):ℝ:=
  radicand e b-2*dot (electricNumerator e b) v*t-lineQuadratic v b*t^2
theorem actual_radial_line(e b v:Vec)(t:ℝ):
    radicand (path e v t) b=linePolynomial e b v t:=by
  simp only [radicand,D,sq,dot,path,electricNumerator,lineQuadratic,linePolynomial]
  ring
theorem numerator_line(e b v:Vec)(t:ℝ):
    dot (electricNumerator (path e v t) b) v=dot (electricNumerator e b) v+t*lineQuadratic v b:=by
  simp only [dot,electricNumerator,path,lineQuadratic,sq]
  ring
theorem polynomial_jet(e b v:Vec)(t:ℝ):
    HasDerivAt (linePolynomial e b v) (-2*(dot (electricNumerator e b) v+t*lineQuadratic v b)) t:=by
  have d:HasDerivAt (fun r:ℝ=>dot (electricNumerator e b) v*2*r) (dot (electricNumerator e b) v*2) t:=by
    simpa only [id_eq,mul_one] using (hasDerivAt_id t).const_mul (dot (electricNumerator e b) v*2)
  have d₂:=((hasDerivAt_pow 2 t).const_mul (lineQuadratic v b))
  have D:=((d.const_sub (radicand e b)).sub d₂)
  convert D using 1
  · funext r;simp only [linePolynomial,Pi.sub_apply];ring
  · ring
theorem actual_electric_line_jet {e b v:Vec}{t:ℝ}(h:0<radicand (path e v t) b):
    HasDerivAt (fun r=>lagrangian (path e v r) b) (dot (displacement (path e v t) b) v) t:=by
  have ne:0<linePolynomial e b v t:=by rwa [actual_radial_line] at h
  have d:=((polynomial_jet e b v t).sqrt ne.ne').const_sub 1
  have ee:(fun r=>lagrangian (path e v r) b)=fun r=>1-sqrt (linePolynomial e b v r):=by
    funext r;unfold lagrangian;rw [actual_radial_line]
  rw [ee]
  apply d.congr_deriv
  rw [←actual_radial_line]
  have dotD:dot (displacement (path e v t) b) v=dot (electricNumerator (path e v t) b) v/
      sqrt (radicand (path e v t) b):=by unfold displacement dot;ring
  rw [dotD,numerator_line]
  ring
theorem path_zero(e v:Vec):path e v 0=e:=by funext i;simp [path]
theorem physical_electric_derivative {e b:Vec}(h:0<radicand e b)(v:Vec):
    HasDerivAt (fun t=>lagrangian (path e v t) b) (dot (displacement e b) v) 0:=by
  simpa only [path_zero] using actual_electric_line_jet (v:=v) (t:=0) (by simpa only [path_zero] using h)
theorem positive_direction {v b:Vec}(vn:v≠0):0<lineQuadratic v b:=
  add_pos_of_pos_of_nonneg (sq_positive vn) (sq_nonneg _)
theorem true_electric_Hessian {e b v:Vec}(h:0<radicand e b)(vn:v≠0):
    let a:=dot (electricNumerator e b) v
    let s:=sqrt (radicand e b)
    HasDerivAt (deriv (fun t=>lagrangian (path e v t) b))
      (lineQuadratic v b/s+a^2/s^3) 0 ∧
    0<lineQuadratic v b/s+a^2/s^3:=by
  dsimp only
  let a:=dot (electricNumerator e b) v
  let s:=sqrt (radicand e b)
  have sp:0<s:=sqrt_pos.mpr h
  have p0:linePolynomial e b v 0=radicand e b:=by simp [linePolynomial]
  have c:Continuous (linePolynomial e b v):=by unfold linePolynomial;fun_prop
  have hp:∀ᶠ t in 𝓝 (0:ℝ),0<linePolynomial e b v t:=
    c.continuousAt.tendsto.eventually (lt_mem_nhds (show 0<linePolynomial e b v 0 by rwa [p0]))
  have eq:deriv (fun t=>lagrangian (path e v t) b)=ᶠ[𝓝 (0:ℝ)]
      fun t=>(a+t*lineQuadratic v b)/sqrt (linePolynomial e b v t):=by
    filter_upwards [hp] with t ht
    have h':0<radicand (path e v t) b:=by rwa [actual_radial_line]
    rw [(actual_electric_line_jet h').deriv]
    unfold displacement dot
    -- Factor the common physical square-root denominator.
    have E:dot (electricNumerator (path e v t) b) v=a+t*lineQuadratic v b:=numerator_line e b v t
    rw [show sqrt (radicand (path e v t) b)=sqrt (linePolynomial e b v t) by rw [actual_radial_line]]
    unfold dot at E
    linear_combination E/(sqrt (linePolynomial e b v t))
  have n:HasDerivAt (fun t:ℝ=>a+t*lineQuadratic v b) (lineQuadratic v b) 0:=by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id (0:ℝ)).mul_const (lineQuadratic v b)).const_add a
  have d:=(polynomial_jet e b v 0).sqrt (by rw [p0];exact h.ne')
  have H:HasDerivAt (fun t=>(a+t*lineQuadratic v b)/sqrt (linePolynomial e b v t))
      (lineQuadratic v b/s+a^2/s^3) 0:=by
    apply (n.div d (by rw [p0];exact sp.ne')).congr_deriv
    rw [p0]
    change (lineQuadratic v b*s-(a+0*lineQuadratic v b)*(-2*(a+0*lineQuadratic v b)/(2*s)))/s^2=_
    field_simp [sp.ne'];ring
  exact ⟨H.congr_of_eventuallyEq eq,add_pos_of_pos_of_nonneg (div_pos (positive_direction vn) sp) (by positivity)⟩
#print axioms physical_electric_derivative
#print axioms true_electric_Hessian
end AdS5CFT4.Moduli.D3BornInfeld
