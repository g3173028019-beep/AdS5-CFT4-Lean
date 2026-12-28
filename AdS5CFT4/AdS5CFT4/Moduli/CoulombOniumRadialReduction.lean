import AdS5CFT4.Moduli.CoulombOniumCartesian
/-! The actual smooth radial scalar sector of the three-dimensional
Laplacian, with the standard u=rψ transformation obtained by genuine
Cartesian partial derivatives. This is the selected s-wave sector
used in the half-line quadratic form. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombOnium
open Real Filter Finset
open scoped BigOperators Topology
def radialField(f:ℝ→ℝ)(x:Space):ℝ:=f (radius x)
theorem radial_partial(f df:ℝ→ℝ)(H:∀r>0,HasDerivAt f (df r) r){x:Space}(hx:x≠0)(i:Fin 3):
 part (radialField f) i x=df (radius x)*x i/radius x:=by
 have E:HasDerivAt f (df (radius x)) (radius (x+(0:ℝ)•axis i)):=by simpa using H _ (radius_pos hx)
 have D:=E.comp (0:ℝ) (radius_jet hx i)
 change deriv (fun t:ℝ=>f (radius (x+t•axis i))) 0=_
 have J:=D.deriv
 change deriv (fun t:ℝ=>f (radius (x+t•axis i))) 0=_ at J
 rw [J]
 ring
theorem radial_second(f df ddf:ℝ→ℝ)(H:∀r>0,HasDerivAt f (df r) r)
 (K:∀r>0,HasDerivAt df (ddf r) r){x:Space}(hx:x≠0)(i:Fin 3):
 part (part (radialField f) i) i x=
   ddf (radius x)*x i^2/(radius x)^2+df (radius x)/radius x-
   df (radius x)*x i^2/(radius x)^3:=by
 have R:=radius_jet hx i
 have U:HasDerivAt (fun t:ℝ=>(x+t•axis i) i) 1 0:=by
  have E:(fun t:ℝ=>(x+t•axis i) i)=fun t=>x i+t:=by
   funext t
   change x i+t*(if i=i then 1 else 0)=_
   simp
  rw [E]
  exact (hasDerivAt_id (0:ℝ)).const_add _
 have A:HasDerivAt df (ddf (radius x)) (radius (x+(0:ℝ)•axis i)):=by simpa using K _ (radius_pos hx)
 have T:=((A.comp (0:ℝ) R).mul U).div R (by simpa using (radius_pos hx).ne')
 have C:ContinuousAt (fun t:ℝ=>x+t•axis i) 0:=by fun_prop
 have N:∀ᶠ t in 𝓝 (0:ℝ),x+t•axis i≠0:=C.eventually_ne (by simpa using hx)
 have E:(fun t:ℝ=>part (radialField f) i (x+t•axis i))=ᶠ[𝓝 (0:ℝ)]
  (fun t:ℝ=>df (radius (x+t•axis i))*(x+t•axis i) i/radius (x+t•axis i)):=N.mono fun t ht=>radial_partial f df H ht i
 change deriv (fun t:ℝ=>part (radialField f) i (x+t•axis i)) 0=_
 rw [E.deriv_eq]
 have J:=T.deriv
 change deriv (fun t:ℝ=>df (radius (x+t•axis i))*(x+t•axis i) i/radius (x+t•axis i)) 0=_ at J
 rw [J]
 simp only [zero_smul,add_zero,Pi.mul_apply,Function.comp_apply,mul_one]
 field_simp [(radius_pos hx).ne']
 <;>ring
theorem actual_radial_laplacian(f df ddf:ℝ→ℝ)(H:∀r>0,HasDerivAt f (df r) r)
 (K:∀r>0,HasDerivAt df (ddf r) r){x:Space}(hx:x≠0):
 laplacian (radialField f) x=ddf (radius x)+2*df (radius x)/radius x:=by
 unfold laplacian
 simp_rw [radial_second f df ddf H K hx]
 simp only [sum_sub_distrib,sum_add_distrib,←sum_div,←mul_sum,Finset.sum_const,nsmul_eq_mul]
 have E:(∑i:Fin 3,x i^2)=(radius x)^2:=by
  unfold radius radSq
  rw [sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)]
 rw [E]
 norm_num
 field_simp [(radius_pos hx).ne']
 <;>ring
def reduced(f:ℝ→ℝ)(r:ℝ):ℝ:=r*f r
def reducedFirst(f df:ℝ→ℝ)(r:ℝ):ℝ:=f r+r*df r
def reducedSecond(df ddf:ℝ→ℝ)(r:ℝ):ℝ:=2*df r+r*ddf r
theorem actual_reduced_first(f df:ℝ→ℝ){r:ℝ}(H:HasDerivAt f (df r) r):
 HasDerivAt (reduced f) (reducedFirst f df r) r:=by
 have E:=(hasDerivAt_id r).mul H
 change HasDerivAt ((id:ℝ→ℝ)*f) (f r+r*df r) r
 simpa using E
theorem actual_reduced_second(f df ddf:ℝ→ℝ){r:ℝ}(H:HasDerivAt f (df r) r)
 (K:HasDerivAt df (ddf r) r):
 HasDerivAt (reducedFirst f df) (reducedSecond df ddf r) r:=by
 have E:=H.add ((hasDerivAt_id r).mul K)
 apply E.congr_deriv
 unfold reducedSecond
 simp
 ring
theorem actual_reduced_hamiltonian(μ κ:ℝ)(f df ddf:ℝ→ℝ)
 (H:∀r>0,HasDerivAt f (df r) r)(K:∀r>0,HasDerivAt df (ddf r) r){x:Space}(hx:x≠0):
 radius x*spatialHamiltonian μ κ (radialField f) x=
   -reducedSecond df ddf (radius x)/(2*μ)-κ/radius x*reduced f (radius x):=by
 unfold spatialHamiltonian reducedSecond reduced
 rw [actual_radial_laplacian f df ddf H K hx]
 unfold radialField
 field_simp [(radius_pos hx).ne']
 <;>ring
#print axioms actual_radial_laplacian
#print axioms actual_reduced_hamiltonian
end AdS5CFT4.Moduli.CoulombOnium
