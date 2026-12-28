import AdS5CFT4.Protected.GiantWorldvolumeFluctMetric

/-! The exact S⁵ oriented RR potential C₄=sin⁴θ dφ∧vol₃
and the regular Cartesian AdS radial C₄ term. In the latter the
pullback is fourth order in the four Cartesian transverse fields
and their three spatial derivatives. Retaining this term ensures
that its absence from the quadratic problem is derived, not an
assumed omission. Overall dimensionless normalization L⁴T₃
will be restored at the measured S³ integral. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantFluct
open Real Matrix Finset
open scoped Classical

def adsWedge(k:LocalMode):ℝ:=Matrix.det (fun i j=>if j=0 then k.Y i else k.dY j i:Matrix (Fin 4) (Fin 4) ℝ)

def adsScaledWedge(k:LocalMode)(t:ℝ):ℝ:=Matrix.det (fun i j=>if j=0 then t*k.Y i else t*k.dY j i:Matrix (Fin 4) (Fin 4) ℝ)

theorem actual_ads_WZ_scaling(k:LocalMode)(t:ℝ):adsScaledWedge k t=t^4*adsWedge k:=by
 unfold adsScaledWedge adsWedge
 have E:(fun i j=>if j=0 then t*k.Y i else t*k.dY j i:Matrix (Fin 4) (Fin 4) ℝ)=
  t • (fun i j=>if j=0 then k.Y i else k.dY j i:Matrix (Fin 4) (Fin 4) ℝ):=by
  ext i j;change (if j=0 then t*k.Y i else t*k.dY j i)=t*(if j=0 then k.Y i else k.dY j i)
  split <;>rfl
 rw [E]
 let M:Matrix (Fin 4) (Fin 4) ℝ:=fun i j=>if j=0 then k.Y i else k.dY j i
 change Matrix.det (t • M)=t^4*Matrix.det M
 rw [Matrix.det_smul];norm_num

def sphereWZFrame(k:LocalMode)(t:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
 fun i j=>if i=0 then ti j+t*k.dpsi j else if i=j then 1 else 0

theorem actual_sphere_WZ_wedge(k:LocalMode)(t:ℝ):(sphereWZFrame k t).det=1+t*k.dpsi 0:=by
 have E:Matrix.det (sphereWZFrame k t)=∑j:Fin 4,(-1:ℝ)^j.val*sphereWZFrame k t 0 j*Matrix.det ((sphereWZFrame k t).submatrix Fin.succ j.succAbove):=Matrix.det_succ_row_zero _
 rw [E]
 norm_num [Fin.sum_univ_succ,sphereWZFrame,ti,Matrix.det_fin_three,Matrix.submatrix,Fin.succAbove] <;>ring

def wz(θ:ℝ)(k:LocalMode)(t:ℝ):ℝ:=sin (θ+t*k.chi)^4*(sphereWZFrame k t).det+adsScaledWedge k t

def wzData(θ:ℝ)(k:LocalMode):Data:=
 ⟨sin θ^4,sin θ^4*k.dpsi 0+4*sin θ^3*cos θ*k.chi,
  (6*sin θ^2*cos θ^2-2*sin θ^4)*k.chi^2+4*sin θ^3*cos θ*k.chi*k.dpsi 0⟩

theorem actual_wz_jet(θ:ℝ)(k:LocalMode):Jet (wz θ k) (wzData θ k):=by
 have E:wz θ k=fun t=>sin (θ+t*k.chi)^4*(1+t*k.dpsi 0)+t^4*adsWedge k:=by
  funext t;rw [wz,actual_sphere_WZ_wedge,actual_ads_WZ_scaling]
 rw [E]
 have H:=jet_add (jet_mul (jet_sin_four θ k.chi) (jet_affine 1 (k.dpsi 0))) (jet_eps4 (adsWedge k))
 convert H using 1
 simp [wzData,jadd,jmul] <;>ring

#print axioms actual_ads_WZ_scaling
#print axioms actual_sphere_WZ_wedge
#print axioms actual_wz_jet
end AdS5CFT4.Protected.GiantFluct
