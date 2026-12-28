import Mathlib
noncomputable section
namespace AdS5CFT4.Moduli.SU3TaubNUT
open Matrix Real Set Filter MeasureTheory
open scoped BigOperators Interval Topology
abbrev V4:=Fin 4→ℝ
abbrev M4:=Matrix (Fin 4) (Fin 4) ℝ

def v (ell r:ℝ):ℝ:=1+ell/r
def u (ell r:ℝ):ℝ:=r/(r+ell)
def u1 (ell r:ℝ):ℝ:=ell/(r+ell)^2
def u2 (ell r:ℝ):ℝ:=-2*ell/(r+ell)^3
def C (ell r:ℝ):ℝ:=1/(r+ell)^2
lemma vp {ell r:ℝ}(he:0<ell)(hr:0<r):0<v ell r:=by unfold v;positivity
lemma ujet {ell r:ℝ}(he:0<ell)(hr:0≤r):HasDerivAt (u ell) (u1 ell r) r:=by
  have hp:0<r+ell:=by linarith
  apply ((hasDerivAt_id r).div ((hasDerivAt_id r).add_const ell) hp.ne').congr_deriv
  unfold u1; simp only [id_eq];field_simp [hp.ne'];ring
lemma u1jet {ell r:ℝ}(he:0<ell)(hr:0≤r):HasDerivAt (u1 ell) (u2 ell r) r:=by
  have hp:0<r+ell:=by linarith
  apply ((hasDerivAt_const r ell).div (((hasDerivAt_id r).add_const ell).pow 2) (pow_ne_zero 2 hp.ne')).congr_deriv
  unfold u2;simp only [Pi.pow_apply,id_eq];field_simp [hp.ne'];ring

def e (i:Fin 4):V4:=fun j=>if j=i then 1 else 0
def wedge (p q:V4):M4:=fun i j=>p i*q j-q i*p j
def eta(θ:ℝ):V4:=![0,0,cos θ,1]
def alpha(ell r θ:ℝ):V4:=u ell r • eta θ
def ar(ell r θ:ℝ):V4:=u1 ell r • eta θ
def ath(ell r θ:ℝ):V4:=(-u ell r*sin θ) • e 2
def partialA(ell r θ:ℝ)(i:Fin 4):V4:=if i=0 then ar ell r θ else if i=1 then ath ell r θ else 0
def field(ell r θ:ℝ):M4:=fun i j=>partialA ell r θ i j-partialA ell r θ j i
theorem actual_alpha_jets {ell r θ:ℝ}(he:0<ell)(hr:0<r)(i:Fin 4):
    HasDerivAt (fun x=>alpha ell x θ i) (ar ell r θ i) r ∧ HasDerivAt (fun x=>alpha ell r x i) (ath ell r θ i) θ:=by
  fin_cases i <;> simp [alpha,ar,ath,eta,e] <;> constructor <;>
    first | exact hasDerivAt_const _ _ | exact ujet he hr.le | exact (ujet he hr.le).mul_const _ | simpa [mul_neg,neg_mul] using (Real.hasDerivAt_cos θ).const_mul (u ell r)

def fieldRad(ell r θ:ℝ):M4:= !![0,0,u2 ell r*cos θ,u2 ell r;0,0,-u1 ell r*sin θ,0;-u2 ell r*cos θ,u1 ell r*sin θ,0,0;-u2 ell r,0,0,0]
def fieldTheta(ell r θ:ℝ):M4:= !![0,0,-u1 ell r*sin θ,0;0,0,-u ell r*cos θ,0;u1 ell r*sin θ,u ell r*cos θ,0,0;0,0,0,0]
def partialF(ell r θ:ℝ)(i:Fin 4):M4:=if i=0 then fieldRad ell r θ else if i=1 then fieldTheta ell r θ else 0
theorem actual_coordinate_form(ell r θ:ℝ):
    field ell r θ=!![0,0,u1 ell r*cos θ,u1 ell r;0,0,-u ell r*sin θ,0;-u1 ell r*cos θ,u ell r*sin θ,0,0;-u1 ell r,0,0,0]:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [field,partialA,ar,ath,eta,e] <;> ring
theorem actual_field_jets {ell r θ:ℝ}(he:0<ell)(hr:0<r)(i j:Fin 4):
    HasDerivAt (fun x=>field ell x θ i j) (fieldRad ell r θ i j) r ∧
    HasDerivAt (fun x=>field ell r x i j) (fieldTheta ell r θ i j) θ:=by
  simp_rw [actual_coordinate_form]
  fin_cases i <;> fin_cases j <;> simp [fieldRad,fieldTheta] <;> constructor <;>
    first | exact hasDerivAt_const _ _ | exact u1jet he hr.le | exact (u1jet he hr.le).neg | exact (u1jet he hr.le).mul_const _ | exact ((u1jet he hr.le).mul_const _).neg | exact (ujet he hr.le).mul_const _ | exact ((ujet he hr.le).mul_const _).neg | simpa [mul_neg,neg_mul] using (Real.hasDerivAt_cos θ).const_mul (u1 ell r) | simpa [mul_neg,neg_mul] using (Real.hasDerivAt_cos θ).const_mul (-(u1 ell r)) | simpa [mul_neg,neg_mul] using (Real.hasDerivAt_sin θ).const_mul (u ell r) | simpa [mul_neg,neg_mul] using (Real.hasDerivAt_sin θ).const_mul (-(u ell r))

theorem actual_d_closed(ell r θ:ℝ)(i j k:Fin 4):
    partialF ell r θ i j k+partialF ell r θ j k i+partialF ell r θ k i j=0:=by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [partialF,fieldRad,fieldTheta] <;> ring
def frame(ell r θ:ℝ):M4:=
  !![sqrt (v ell r),0,0,0;0,sqrt (v ell r)*r,0,0;0,0,sqrt (v ell r)*r*sin θ,0;0,0,ell/sqrt (v ell r)*cos θ,ell/sqrt (v ell r)]
def orth(ell r:ℝ):M4:=C ell r • (wedge (e 0) (e 3)-wedge (e 1) (e 2))
theorem actual_frame_form {ell r θ:ℝ}(he:0<ell)(hr:0<r):
    field ell r θ=C ell r • (wedge (frame ell r θ 0) (frame ell r θ 3)-wedge (frame ell r θ 1) (frame ell r θ 2)):=by
  have hv:=vp he hr
  have hs:=Real.sqrt_pos.2 hv
  have hq: (sqrt (v ell r))^2=v ell r:=Real.sq_sqrt hv.le
  have hden:0<r+ell:=by linarith
  rw [actual_coordinate_form]
  ext i j
  have hq' : sqrt (v ell r)*sqrt (v ell r)=v ell r := by nlinarith [hq]
  fin_cases i <;> fin_cases j <;> simp [frame,wedge,C,u,u1] <;>
    field_simp [hs.ne',hr.ne',hden.ne'] <;>ring_nf <;> try rw [hq] <;> try unfold v <;> field_simp [hr.ne'] <;>ring

def star (F:M4):M4:= !![0,F 2 3,-F 1 3,F 1 2;-F 2 3,0,F 0 3,-F 0 2;F 1 3,-F 0 3,0,F 0 1;-F 1 2,F 0 2,-F 0 1,0]
theorem actual_hodge(ell r:ℝ):star (orth ell r)= -orth ell r:=by
  ext i j;fin_cases i <;> fin_cases j <;> simp [star,orth,wedge,e] <;> ring
def norm2 (F:M4):ℝ:=(1/2)*∑ i:Fin 4,∑ j:Fin 4,(F i j)^2
theorem actual_point_norm(ell r:ℝ):norm2 (orth ell r)=2*(C ell r)^2:=by simp [norm2,orth,wedge,e,Fin.sum_univ_succ];ring
theorem actual_volume {ell r θ:ℝ}(he:0<ell)(hr:0<r): (frame ell r θ).det=ell*v ell r*r^2*sin θ:=by
  have hs:=Real.sqrt_pos.2 (vp he hr)
  have hq:=Real.sq_sqrt (vp he hr).le
  have hl:(frame ell r θ).IsLowerTriangular:=by
    intro i j h
    change i<j at h
    fin_cases i <;> fin_cases j <;> simp_all [frame]
  rw [det_of_isLowerTriangular _ hl]
  norm_num [frame,Fin.prod_univ_succ]
  calc
   _=(sqrt (v ell r))^2*ell*r^2*sin θ:=by field_simp [hs.ne'] <;>ring
   _=_:=by rw [hq];ring

def radialDensity(ell r:ℝ):ℝ:=2*ell*r/(r+ell)^3
theorem actual_norm_density {ell r θ:ℝ}(he:0<ell)(hr:0<r):
    norm2 (orth ell r)*(frame ell r θ).det=radialDensity ell r*sin θ:=by
  rw [actual_point_norm,actual_volume he hr]
  unfold C radialDensity v
  field_simp [hr.ne',show r+ell≠0 by linarith] <;> ring
lemma primitive_jet {ell r:ℝ}(he:0<ell)(hr:0≤r):HasDerivAt (fun x=>u ell x^2) (radialDensity ell r) r:=by
  apply ((ujet he hr).pow 2).congr_deriv
  unfold radialDensity u u1
  have H:r+ell≠0:=by linarith
  field_simp [H] <;>ring_nf
  field_simp [H] <;>ring
lemma primitive_top(ell:ℝ):Tendsto (fun r=>u ell r^2) atTop (𝓝 1):=by
  have z:Tendsto (fun r:ℝ=>ell/r) atTop (𝓝 0):=tendsto_const_nhds.div_atTop tendsto_id
  have h:Tendsto (fun r:ℝ=>1+ell/r) atTop (𝓝 (1:ℝ)):=by simpa using tendsto_const_nhds.add z
  have hi:=((h.inv₀ (by norm_num: (1:ℝ)≠0)).pow 2)
  apply (show Tendsto (fun r:ℝ=>((1+ell/r)⁻¹)^2) atTop (𝓝 1) by simpa using hi).congr'
  filter_upwards [eventually_gt_atTop (|ell|+1)] with r hr
  have hp:0<r:=by linarith [abs_nonneg ell]
  have hd:0<r+ell:=by linarith [neg_abs_le ell]
  unfold u
  field_simp [hp.ne',hd.ne',show 1+ell/r≠0 by
    intro h0;apply hd.ne';field_simp [hp.ne'] at h0;linarith] <;> ring

theorem actual_radial_norm {ell:ℝ}(he:0<ell):
    IntegrableOn (radialDensity ell) (Ioi 0) ∧ (∫r in Ioi (0:ℝ),radialDensity ell r)=1:=by
  have D:∀r∈Ici (0:ℝ),HasDerivAt (fun x=>u ell x^2) (radialDensity ell r) r:=fun r hr=>primitive_jet he hr
  have P:∀r∈Ioi (0:ℝ),0≤radialDensity ell r:=by intro r hr;have h:0<r:=hr;unfold radialDensity;positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' D P (primitive_top ell),?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' D P (primitive_top ell)]
  simp [u]
def fullNorm(ell:ℝ):ℝ:=(∫θ in (0:ℝ)..π,sin θ)*(∫φ in (0:ℝ)..(2*π), (1:ℝ))*(∫ψ in (0:ℝ)..(4*π), (1:ℝ))*(∫r in Ioi (0:ℝ),radialDensity ell r)
theorem actual_L2 {ell:ℝ}(he:0<ell):fullNorm ell=16*π^2:=by
  rw [fullNorm,(actual_radial_norm he).2,integral_sin]
  simp [intervalIntegral.integral_const];ring
def polarLiouville(R a dR da:ℝ):ℝ:=R*cos a*(dR*sin a+R*cos a*da)-R*sin a*(dR*cos a-R*sin a*da)
theorem polar_pull(R a dR da:ℝ):polarLiouville R a dR da=R^2*da:=by
  unfold polarLiouville
  nlinarith [congrArg (fun x:ℝ=>R^2*da*x) (Real.sin_sq_add_cos_sq a)]
def hopfLiouville(ρ θ φ ψ dp dq dρ dθ:ℝ):ℝ:=
  polarLiouville (ρ*cos (θ/2)) ((ψ+φ)/2) (dρ*cos (θ/2)-ρ*sin (θ/2)*dθ/2) ((dq+dp)/2)+
  polarLiouville (ρ*sin (θ/2)) ((ψ-φ)/2) (dρ*sin (θ/2)+ρ*cos (θ/2)*dθ/2) ((dq-dp)/2)
theorem actual_hopf_pull(ρ θ φ ψ dp dq dρ dθ:ℝ):
    hopfLiouville ρ θ φ ψ dp dq dρ dθ=ρ^2/2*(dq+cos θ*dp):=by
  unfold hopfLiouville
  rw [polar_pull,polar_pull,show cos θ=cos (2*(θ/2)) by congr 1;ring,Real.cos_two_mul]
  nlinarith [congrArg (fun x:ℝ=>ρ^2*dq*x) (Real.sin_sq_add_cos_sq (θ/2)),congrArg (fun x:ℝ=>ρ^2*dp*x) (Real.sin_sq_add_cos_sq (θ/2))]
theorem actual_nut_alpha {ell ρ θ φ ψ dp dq dρ dθ:ℝ}(he:0<ell):
    u ell (ρ^2/(4*ell))*(dq+cos θ*dp)=
      2/(ρ^2+4*ell^2)*hopfLiouville ρ θ φ ψ dp dq dρ dθ:=by
  rw [actual_hopf_pull]
  unfold u
  have hd:0<ρ^2+4*ell^2:=by positivity
  have hd2:0<ρ^2/(4*ell)+ell:=by positivity
  field_simp [he.ne',hd.ne',hd2.ne'] <;>ring
def nutDen (ell:ℝ)(x:V4):ℝ:=(∑ i:Fin 4,x i^2)+4*ell^2
def nutAlpha(ell:ℝ)(x:V4):V4:=(2/nutDen ell x) • ![-x 1,x 0,-x 3,x 2]
theorem actual_nut_smooth {ell:ℝ}(he:0<ell)(i:Fin 4):ContDiff ℝ ⊤ (fun x:V4=>nutAlpha ell x i):=by
  have hd:∀x:V4,nutDen ell x≠0:=by intro x;unfold nutDen;positivity
  have hn:ContDiff ℝ ⊤ (nutDen ell):=by unfold nutDen;fun_prop
  have ha:ContDiff ℝ ⊤ (fun x:V4=>2/nutDen ell x):=contDiff_const.div hn hd
  fin_cases i <;> simp [nutAlpha] <;> fun_prop
#print axioms actual_alpha_jets
#print axioms actual_field_jets
#print axioms actual_d_closed
#print axioms actual_hodge
#print axioms actual_frame_form
#print axioms actual_L2
#print axioms actual_nut_alpha
#print axioms actual_nut_smooth
end AdS5CFT4.Moduli.SU3TaubNUT
