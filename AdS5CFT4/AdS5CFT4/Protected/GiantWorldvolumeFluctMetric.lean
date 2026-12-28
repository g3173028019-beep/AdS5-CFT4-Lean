import AdS5CFT4.Protected.GiantWorldvolumeElementaryJets

/-! Exact original induced local metric for an interior spherical
D3 giant with four Cartesian AdS transverse coordinates Y and two
sphere transverse χ,ψ. Dimensionless global AdS time and local
unit-S³ orthonormal spatial frame (indices 1,2,3). No angular
homogeneity imposed. The exact ambient Cartesian AdS spatial
metric is δ_AB−Y_A Y_B/(1+Y·Y); the S⁵ metric is the ordinary
round polar form dθ²+cos²θ dφ²+sin²θ dΩ₃². Perturb all fields
and their first derivatives by the same ε around φ=t. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Finset Matrix
open scoped Classical
abbrev Four:=Fin 4→ℝ

def dot(u v:Four):ℝ:=∑a:Fin 4,u a*v a
def ti(i:Fin 4):ℝ:=if i=0 then 1 else 0
def gi(i j:Fin 4):ℝ:=if i=j∧i≠0 then 1 else 0

structure LocalMode where
 chi : ℝ
 dchi : Four
 dpsi : Four
 Y : Four
 dY : Fin 4→Four

/-- Pullback of the exact dimensionless metric to the actual static
worldvolume frame after specifying the tangent first jets. -/
def metric(θ:ℝ)(k:LocalMode)(t:ℝ)(i j:Fin 4):ℝ:=
 -(1+t^2*dot k.Y k.Y)*ti i*ti j+
 t^2*(dot (k.dY i) (k.dY j)+k.dchi i*k.dchi j)-
 t^4*(dot k.Y (k.dY i)*dot k.Y (k.dY j))/(1+t^2*dot k.Y k.Y)+
 cos (θ+t*k.chi)^2*(ti i+t*k.dpsi i)*(ti j+t*k.dpsi j)+
 sin (θ+t*k.chi)^2*gi i j

structure Tangent where
 time : ℝ
 y : Four
 polar : ℝ
 azimuth : ℝ
 sphere : Fin 3→ℝ

def ambient(θ:ℝ)(y:Four)(u v:Tangent):ℝ:=
 -(1+dot y y)*u.time*v.time+dot u.y v.y-
 (dot y u.y*dot y v.y)/(1+dot y y)+u.polar*v.polar+
 cos θ^2*u.azimuth*v.azimuth+sin θ^2*(∑a:Fin 3,u.sphere a*v.sphere a)

def tangent(k:LocalMode)(t:ℝ)(i:Fin 4):Tangent:=⟨ti i,fun a=>t*k.dY i a,t*k.dchi i,ti i+t*k.dpsi i,fun a=>if a.succ=i then 1 else 0⟩

lemma dot_scaled_left(t:ℝ)(u v:Four):dot (fun a=>t*u a) v=t*dot u v:=by
 unfold dot;rw [mul_sum];apply sum_congr rfl;intro a ha;ring
lemma dot_scaled_right(t:ℝ)(u v:Four):dot u (fun a=>t*v a)=t*dot u v:=by
 unfold dot;rw [mul_sum];apply sum_congr rfl;intro a ha;ring
lemma spatial_gram(i j:Fin 4):
 (∑a:Fin 3,(if a.succ=i then 1 else 0)*(if a.succ=j then 1 else 0):ℝ)=gi i j:=by
 fin_cases i <;>fin_cases j <;>norm_num [gi,Fin.sum_univ_succ]

theorem original_metric_pullback(θ:ℝ)(k:LocalMode)(t:ℝ)(i j:Fin 4):
 ambient (θ+t*k.chi) (fun a=>t*k.Y a) (tangent k t i) (tangent k t j)=metric θ k t i j:=by
 unfold ambient tangent metric
 simp only [dot_scaled_left,dot_scaled_right,spatial_gram]
 ring

def metricData(θ:ℝ)(k:LocalMode)(i j:Fin 4):Data:=
 let s:=sin θ;let c:=cos θ
 ⟨s^2*(gi i j-ti i*ti j),
  2*s*c*k.chi*(gi i j-ti i*ti j)+c^2*(ti i*k.dpsi j+k.dpsi i*ti j),
  -dot k.Y k.Y*ti i*ti j+dot (k.dY i) (k.dY j)+k.dchi i*k.dchi j+c^2*k.dpsi i*k.dpsi j-
   2*s*c*k.chi*(ti i*k.dpsi j+k.dpsi i*ti j)+(s^2-c^2)*k.chi^2*ti i*ti j+(c^2-s^2)*k.chi^2*gi i j⟩

theorem actual_metric_jet(θ:ℝ)(k:LocalMode)(i j:Fin 4):Jet (fun t=>metric θ k t i j) (metricData θ k i j):=by
 have A:=jet_mul (jet_mul (jet_neg (jet_add (jet_const 1) (jet_eps2 (dot k.Y k.Y)))) (jet_const (ti i))) (jet_const (ti j))
 have B:=jet_eps2 (dot (k.dY i) (k.dY j)+k.dchi i*k.dchi j)
 have C:=jet_radial_tail (dot k.Y (k.dY i)*dot k.Y (k.dY j)) (dot k.Y k.Y)
 have D:=jet_mul (jet_mul (jet_cos_sq θ k.chi) (jet_affine (ti i) (k.dpsi i))) (jet_affine (ti j) (k.dpsi j))
 have E:=jet_mul (jet_sin_sq θ k.chi) (jet_const (gi i j))
 have H:=jet_add (jet_add (jet_sub (jet_add A B) C) D) E
 convert H using 1
 · unfold metric; rfl
 · simp only [metricData,jmul,jneg,jadd,jsub,jconst]
   congr 1
   · nlinarith [mul_assoc (sin θ^2) (ti i) (ti j),congrArg (fun z:ℝ=>z*ti i*ti j) (Real.sin_sq_add_cos_sq θ)]
   · ring
   · ring

#print axioms original_metric_pullback
#print axioms actual_metric_jet
end AdS5CFT4.Protected.GiantFluct
