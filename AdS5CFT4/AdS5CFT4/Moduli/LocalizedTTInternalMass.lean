import AdS5CFT4.Moduli.LocalizedTTCurvature
/-! Genuine first internal harmonic in the regular round S⁵ graph
chart. Its value at the selected north pole is 1, its first derivatives
vanish and its Hessian is minus the round metric. Evaluate the extra
mixed Ricci derivative ∂αΓᵅ_rr for an exponential perturbation of g_rr.
The angular contribution is +5 ε B/(2L²) to Rʳᵣ, without inserting a
postulated KK mass into the radial equation. -/
noncomputable section
namespace AdS5CFT4.Moduli.Localized.GL
open Localized Real
open scoped BigOperators

abbrev Internal:=Ang 5
def Y(y:Internal):ℝ:=graphHeight y
def Yjet(y:Internal)(i:Fin 5):ℝ:=-y i/sqrt (1-ysq y)
theorem Y_north:Y 0=1:=by norm_num [Y,graphHeight,ysq]
theorem Y_jet {y:Internal}(hy:ysq y<1)(i:Fin 5):
    HasDerivAt (fun t=>Y (ypath y i t)) (Yjet y i) 0:=height_jet hy i
theorem Yjet_north(i:Fin 5):Yjet 0 i=0:=by simp [Yjet,ysq]
theorem Yjet_deriv(i j:Fin 5):
    HasDerivAt (fun t=>Yjet (ypath (0:Internal) j t) i) (-δ j i) 0:=by
  have eq:(fun t=>Yjet (ypath (0:Internal) j t) i)=fun t:ℝ=> -t*δ j i/sqrt (1-t^2):=by
    funext t
    unfold Yjet
    rw [ysq_path]
    simp [ypath,ysq]
  rw [eq]
  have d:HasDerivAt (fun t:ℝ=>sqrt (1-t^2)) 0 0:=by
    have h:=(((hasDerivAt_pow 2 (0:ℝ)).const_sub 1).sqrt (by norm_num))
    convert h using 1 <;>norm_num [Pi.pow_apply]
  have e:HasDerivAt (fun t:ℝ=> -t*δ j i) (-δ j i) 0:=by
    simpa using ((hasDerivAt_id (0:ℝ)).neg.mul_const (δ j i))
  convert e.div d (by norm_num) using 1 <;>norm_num

def internalInverse(L:ℝ)(y:Internal)(i j:Fin 5):ℝ:=
  (δ i j-y i*y j)/L^2
theorem internal_inverse_actual {L:ℝ}{y:Internal}(lp:0<L)(hy:ysq y<1)(i j:Fin 5):
    (∑k:Fin 5,internalInverse L y i k*(L^2*graphMetric y k j))=δ i j:=by
  have eq(k:Fin 5):internalInverse L y i k*(L^2*graphMetric y k j)=
      δ i k*δ k j - y i*y k*δ k j +
      δ i k*y k*y j/(1-ysq y)-y i*y j*(y k)^2/(1-ysq y):=by
    unfold internalInverse graphMetric
    field_simp [lp.ne',(sub_pos.mpr hy).ne'];ring
  simp_rw [eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,←Finset.sum_div,←Finset.mul_sum]
  have e:(∑k:Fin 5,δ i k*δ k j)=δ i j:=by simp [δ,ite_mul,mul_ite,Finset.sum_ite_eq']
  have h:(∑k:Fin 5,y i*y k*δ k j)=y i*y j:=by simp [δ,mul_ite,Finset.sum_ite_eq]
  have q:(∑k:Fin 5,δ i k*y k*y j)=y i*y j:=by simp [δ,ite_mul,Finset.sum_ite_eq']
  rw [Finset.sum_sub_distrib,e,h,q]
  change δ i j-y i*y j+y i*y j/(1-ysq y)-y i*y j*ysq y/(1-ysq y)=δ i j
  field_simp [(sub_pos.mpr hy).ne']
  ring
theorem internalInverse_north(L:ℝ)(i j:Fin 5):internalInverse L 0 i j=δ i j/L^2:=by
  simp [internalInverse]
theorem internalInverse_jet(L:ℝ)(i j k:Fin 5):
    HasDerivAt (fun t=>internalInverse L (ypath (0:Internal) k t) i j) 0 0:=by
  have eq:(fun t=>internalInverse L (ypath (0:Internal) k t) i j)=
      (fun t:ℝ=>(δ i j-t^2*δ k i*δ k j)/L^2):=by
    funext t
    simp [internalInverse,ypath]
    ring
  rw [eq]
  convert (((((hasDerivAt_pow 2 (0:ℝ)).mul_const (δ k i)).mul_const (δ k j)).const_sub (δ i j)).div_const (L^2)) using 1 <;>norm_num

/-- The actual positive radial metric coefficient at fixed exterior r,
for a finite angular deformation exp(ε B(r) Y). -/
def deformedRR(g e B:ℝ)(y:Internal):ℝ:=g*exp (e*B*Y y)
theorem deformedRR_angular {y:Internal}(hy:ysq y<1)(g e B:ℝ)(i:Fin 5):
    HasDerivAt (fun t=>deformedRR g e B (ypath y i t))
      (deformedRR g e B y*e*B*Yjet y i) 0:=by
  have d:=(((Y_jet hy i).const_mul (e*B)).exp).const_mul g
  have j0:ypath y i 0=y:=by funext k;simp [ypath]
  apply d.congr_deriv
  rw [j0];unfold deformedRR;ring
def angularRRJet(g e B:ℝ)(y:Internal)(i:Fin 5):ℝ:=
  deformedRR g e B y*e*B*Yjet y i
theorem angularRRJet_second(g e B:ℝ)(i j:Fin 5):
    HasDerivAt (fun t=>angularRRJet g e B (ypath (0:Internal) j t) i)
      (-(g*exp (e*B))*e*B*δ j i) 0:=by
  have d:=(((deformedRR_angular (y:=(0:Internal)) (g:=g) (e:=e) (B:=B) (by simp [ysq]) j).mul_const e).mul_const B).mul
    (Yjet_deriv i j)
  -- Expose the actual functions, then reduce the first jet at the pole.
  have zz:ypath (0:Internal) j 0=0:=by funext k;simp [ypath]
  simp [angularRRJet,zz,Yjet_north,Y_north,deformedRR] at d ⊢
  convert d using 1 <;>ring

/-- The surviving Christoffel Γ^i_rr of the genuine block-diagonal
deformed metric (sphere block fixed) is −g^{ij}∂_j g_rr/2. -/
def internalRRConnection(L g e B:ℝ)(y:Internal)(i:Fin 5):ℝ:=
  -1/2*∑j:Fin 5,internalInverse L y i j*angularRRJet g e B y j
theorem internalRRConnection_north(L g e B:ℝ)(i:Fin 5):
    internalRRConnection L g e B 0 i=0:=by simp [internalRRConnection,angularRRJet,Yjet_north]
theorem internalRRConnection_deriv(L g e B:ℝ)(i k:Fin 5):
    HasDerivAt (fun t=>internalRRConnection L g e B (ypath (0:Internal) k t) i)
      (g*exp (e*B)*e*B/(2*L^2)*δ i k) 0:=by
  have h:HasDerivAt (fun t=>∑j:Fin 5,internalInverse L (ypath (0:Internal) k t) i j*
        angularRRJet g e B (ypath (0:Internal) k t) j)
      (∑j:Fin 5,(0*angularRRJet g e B (ypath (0:Internal) k 0) j+
        internalInverse L (ypath (0:Internal) k 0) i j*
          (-(g*exp (e*B))*e*B*δ k j))) 0:=by
    apply HasDerivAt.fun_sum
    intro j _
    exact (internalInverse_jet L i j k).mul (angularRRJet_second g e B j k)
  have eq:ypath (0:Internal) k 0=0:=by funext x;simp [ypath]
  apply (h.const_mul (-1/2)).congr_deriv
  simp only [eq,zero_mul,zero_add,internalInverse_north]
  have hsum:(∑j:Fin 5,δ i j/L^2*(-(g*exp (e*B))*e*B*δ k j))=
      -(g*exp (e*B))*e*B/(L^2)*δ i k:=by
    simp [δ,ite_div,ite_mul,mul_ite,Finset.sum_ite_eq']
    by_cases h:i=k
    · subst k;simp;ring
    · simp [h,Ne.symm h]
  rw [hsum];ring
def internalRadialRicci(L g e B:ℝ):ℝ:=
  (deformedRR g e B 0)⁻¹*∑i:Fin 5,
    deriv (fun t=>internalRRConnection L g e B (ypath (0:Internal) i t) i) 0
theorem actual_internal_radial_Ricci {L g:ℝ}(lp:0<L)(gp:0<g)(e B:ℝ):
    internalRadialRicci L g e B=5*e*B/(2*L^2):=by
  unfold internalRadialRicci
  simp only [(internalRRConnection_deriv L g e B _ _).deriv,δ,if_true,mul_one,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,deformedRR,Y_north]
  have nz:exp (e*B)≠0:=(exp_pos _).ne'
  field_simp [lp.ne',gp.ne',nz];ring
theorem linear_internal_mass {L g:ℝ}(lp:0<L)(gp:0<g)(B:ℝ):
    HasDerivAt (fun e=>internalRadialRicci L g e B) (5*B/(2*L^2)) 0:=by
  have eq:(fun e=>internalRadialRicci L g e B)=(fun e=>5*e*B/(2*L^2)):=
    funext (fun e=>actual_internal_radial_Ricci lp gp e B)
  rw [eq]
  convert ((((hasDerivAt_id (0:ℝ)).const_mul 5).mul_const B).div_const (2*L^2)) using 1 <;>norm_num
#print axioms Yjet_deriv
#print axioms actual_internal_radial_Ricci
#print axioms linear_internal_mass
end AdS5CFT4.Moduli.Localized.GL
