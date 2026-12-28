import AdS5CFT4.Moduli.D3EllipsoidRadiusJet
/-! Six Cartesian derivatives for the actual confocal D3 warp.
The derivative jet is constructed from the already proved
positive-radius root, with all mixed directions retained. -/
noncomputable section
namespace AdS5CFT4.Moduli.Ellipsoid
open Real Filter Finset
open scoped BigOperators Topology
def invP (a:R6)(y:D3Transverse)(i:Fin 6):ℝ:=(p a (radiusSq a y) i)⁻¹
def momentE (a:R6)(y:D3Transverse):ℝ:=∑i:Fin 6,z a y i^2*invP a y i
def momentU (a:R6)(y:D3Transverse):ℝ:=∑i:Fin 6,z a y i^2*invP a y i^2
def momentB (a:R6)(y:D3Transverse):ℝ:=∑i:Fin 6,invP a y i
def momentC (a:R6)(y:D3Transverse):ℝ:=∑i:Fin 6,invP a y i^2
def K (a:R6)(y:D3Transverse):ℝ:= -momentB a y/2+2*momentE a y/radD a y
def logWarp (L:ℝ)(a:R6)(y:D3Transverse):ℝ:=
    4*log L-(∑i:Fin 6,log (p a (radiusSq a y) i))/2-log (radD a y)
def G (a:R6)(y:D3Transverse)(i:Fin 6):ℝ:=sGrad a y i*(K a y-invP a y i)
def δ (i j:Fin 6):ℝ:=if i=j then 1 else 0
theorem p_jet {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i j:Fin 6):
    HasDerivAt (fun t=>p a (radiusSq a (ray y j t)) i) (sGrad a y j) 0:=
  (actual_radius_deriv an hy j).add_const (a i)
theorem invP_jet {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i j:Fin 6):
    HasDerivAt (fun t=>invP a (ray y j t) i) (-(invP a y i)^2*sGrad a y j) 0:=by
  have nz:p a (radiusSq a (ray y j 0)) i≠0:=by rw [ray_zero];exact (p_pos an (radius_spec hy).1 i).ne'
  apply ((p_jet an hy i j).inv nz).congr_deriv
  simp [ray_zero,invP];ring
theorem z_jet {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i j:Fin 6):
    HasDerivAt (fun t=>z a (ray y j t) i)
      (δ i j*invP a y i-z a y i*invP a y i*sGrad a y j) 0:=by
  have nz:p a (radiusSq a (ray y j 0)) i≠0:=by rw [ray_zero];exact (p_pos an (radius_spec hy).1 i).ne'
  apply ((ray_deriv y j i).div (p_jet an hy i j) nz).congr_deriv
  simp only [ray_zero,δ,invP,z]
  have pt:=p_pos an (radius_spec hy).1 i
  field_simp [pt.ne'] <;>ring
theorem radD_jet {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(j:Fin 6):
    HasDerivAt (fun t=>radD a (ray y j t))
      (2*z a y j*invP a y j-2*momentE a y*sGrad a y j) 0:=by
  simp_rw [radD_sq]
  have T:HasDerivAt (fun t=>∑i:Fin 6,z a (ray y j t) i^2)
      (∑i:Fin 6,2*z a y i*(δ i j*invP a y i-z a y i*invP a y i*sGrad a y j)) 0:=by
    apply HasDerivAt.fun_sum
    intro i _
    have h:=(z_jet an hy i j).pow 2
    change HasDerivAt (fun t=>z a (ray y j t) i^2) _ 0 at h
    simpa [ray_zero] using h
  apply T.congr_deriv
  have e(i:Fin 6):2*z a y i*(δ i j*invP a y i-z a y i*invP a y i*sGrad a y j)=
      (if i=j then 2*z a y j*invP a y j else 0)-2*(z a y i^2*invP a y i)*sGrad a y j:=by
    unfold δ;split_ifs with hij <;>subst_vars <;>ring
  simp only [e,sum_sub_distrib,sum_ite_eq',mem_univ,if_true,←sum_mul,←mul_sum,momentE]
theorem E_jet {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(j:Fin 6):
    HasDerivAt (fun t=>momentE a (ray y j t))
      (2*z a y j*invP a y j^2-3*momentU a y*sGrad a y j) 0:=by
  unfold momentE
  have T:HasDerivAt (fun t=>∑i:Fin 6,z a (ray y j t) i^2*invP a (ray y j t) i)
      (∑i:Fin 6,((if i=j then 2*z a y j*invP a y j^2 else 0)-3*(z a y i^2*invP a y i^2)*sGrad a y j)) 0:=by
    apply HasDerivAt.fun_sum;intro i _
    apply (((z_jet an hy i j).pow 2).mul (invP_jet an hy i j)).congr_deriv
    simp only [Nat.cast_ofNat,show 2-1=1 by decide,pow_one,Pi.pow_apply,ray_zero,δ]
    split_ifs with hij <;>subst_vars <;>ring
  apply T.congr_deriv
  simp only [sum_sub_distrib,sum_ite_eq',mem_univ,if_true,←sum_mul,←mul_sum,momentU]
theorem B_jet {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(j:Fin 6):
    HasDerivAt (fun t=>momentB a (ray y j t)) (-momentC a y*sGrad a y j) 0:=by
  unfold momentB
  apply (HasDerivAt.fun_sum (u:=(univ:Finset (Fin 6))) (fun i _=>invP_jet an hy i j)).congr_deriv
  unfold momentC
  rw [←sum_neg_distrib,sum_mul]
theorem sGrad_jet {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(i j:Fin 6):
    HasDerivAt (fun t=>sGrad a (ray y j t) i)
      (2*δ i j*invP a y i/radD a y-
        sGrad a y i*sGrad a y j*(invP a y i+invP a y j-2*momentE a y/radD a y)) 0:=by
  have nz:radD a (ray y j 0)≠0:=by rw [ray_zero];exact (radD_pos an hy).ne'
  unfold sGrad at *
  apply (((z_jet an hy i j).const_mul 2).div (radD_jet an hy j) nz).congr_deriv
  simp only [ray_zero]
  unfold sGrad
  field_simp [(radD_pos an hy).ne'] <;>ring
theorem K_jet {a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(j:Fin 6):
    HasDerivAt (fun t=>K a (ray y j t))
      (sGrad a y j*(momentC a y/2+2*invP a y j^2-
      6*momentU a y/radD a y-2*momentE a y*invP a y j/radD a y+
      4*momentE a y^2/radD a y^2)) 0:=by
  have nz:radD a (ray y j 0)≠0:=by rw [ray_zero];exact (radD_pos an hy).ne'
  unfold K
  apply ((((B_jet an hy j).neg.div_const 2).fun_add
    (((E_jet an hy j).const_mul 2).div (radD_jet an hy j) nz))).congr_deriv
  simp only [ray_zero]
  unfold sGrad
  field_simp [(radD_pos an hy).ne'] <;>ring
theorem logWarp_jet {L:ℝ}{a:R6}{y:D3Transverse}(an:∀i,0≤a i)(hy:Exterior a y)(j:Fin 6):
    HasDerivAt (fun t=>logWarp L a (ray y j t)) (G a y j) 0:=by
  have nz:radD a (ray y j 0)≠0:=by rw [ray_zero];exact (radD_pos an hy).ne'
  have h:HasDerivAt (fun t=>∑i:Fin 6,log (p a (radiusSq a (ray y j t)) i))
      (∑i:Fin 6,sGrad a y j*invP a y i) 0:=by
    apply HasDerivAt.fun_sum;intro i _
    have n:p a (radiusSq a (ray y j 0)) i≠0:=by rw [ray_zero];exact (p_pos an (radius_spec hy).1 i).ne'
    simpa [invP,ray_zero,div_eq_mul_inv] using (p_jet an hy i j).log n
  unfold logWarp
  apply ((((h.div_const 2).const_sub (4*log L)).fun_sub ((radD_jet an hy j).log nz))).congr_deriv
  simp only [ray_zero,←mul_sum,momentB]
  unfold G K sGrad momentB
  field_simp [(radD_pos an hy).ne'] <;>ring

#print axioms invP_jet
#print axioms z_jet
#print axioms radD_jet
#print axioms E_jet
#print axioms sGrad_jet
#print axioms K_jet
#print axioms logWarp_jet
end AdS5CFT4.Moduli.Ellipsoid
