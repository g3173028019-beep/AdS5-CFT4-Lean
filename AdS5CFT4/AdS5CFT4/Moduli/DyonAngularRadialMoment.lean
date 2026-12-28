import AdS5CFT4.Protected.ContactFrame
/-! Actual ordinary three-dimensional Euclidean angular moment for
the Maxwell two-source field-angular momentum. Reuse only common
positive radial-mass and Feynman integration mathematics. -/
noncomputable section
namespace AdS5CFT4.Moduli.DyonAngular
open Real MeasureTheory Set Filter Finset
open AdS5CFT4.Protected.Witten AdS5CFT4.Protected.Witten.Contact
open scoped BigOperators
abbrev V:=E 3
abbrev I:=Fin 3

def rho(x:V):ℝ:=x 0^2+x 1^2
def rad(d M:ℝ)(x:V):ℝ:=(‖x‖^2+M)^(-d)

theorem gamma3half:Gamma (3/2:ℝ)=sqrt π/2:=by
  rw [show (3/2:ℝ)=1/2+1 by norm_num,Gamma_add_one (by norm_num),Gamma_one_half_eq]
  ring

theorem pi3half:π^(3/2:ℝ)=π*sqrt π:=by
  rw [show (3/2:ℝ)=1+1/2 by norm_num,rpow_add pi_pos,rpow_one,←sqrt_eq_rpow]

theorem kernel2:kernelMass 3 2=π^2:=by
  rw [kernelMass_gamma _ (by norm_num:((3:ℕ):ℝ)/2<2)]
  norm_num [Gamma_two,Gamma_one_half_eq,pi3half]
  rw [mul_assoc,←pow_two,sq_sqrt pi_pos.le]
  ring

theorem kernel3:kernelMass 3 3=π^2/4:=by
  rw [kernelMass_gamma _ (by norm_num:((3:ℕ):ℝ)/2<3)]
  norm_num [Gamma_nat_eq_factorial,gamma3half,pi3half]
  have h:=sq_sqrt pi_pos.le
  ring_nf
  rw [h]
  ring

theorem mass2 {M:ℝ}(Mp:0<M):(∫x:V,rad 2 M x)=π^2/sqrt M:=by
  have E:=centered (n:=3) (d:=2) Mp (0:V)
  simp only [dist_zero_right] at E
  change (∫x:V,rad 2 M x)=_ at E
  rw [E,kernel2]
  rw [show ((3:ℕ):ℝ)/2-2= -(1/2) by norm_num,rpow_neg Mp.le,←sqrt_eq_rpow]
  ring

theorem mass3 {M:ℝ}(Mp:0<M):(∫x:V,rad 3 M x)=π^2/(4*M*sqrt M):=by
  have E:=centered (n:=3) (d:=3) Mp (0:V)
  simp only [dist_zero_right] at E
  change (∫x:V,rad 3 M x)=_ at E
  rw [E,kernel3]
  rw [show ((3:ℕ):ℝ)/2-3= -(3/2) by norm_num,rpow_neg Mp.le,
    show (3/2:ℝ)=1+1/2 by norm_num,rpow_add Mp,rpow_one,←sqrt_eq_rpow]
  ring

theorem rad2_L1 {M:ℝ}(Mp:0<M):Integrable (rad 2 M):=by
  apply Integrable.of_integral_ne_zero
  rw [mass2 Mp];positivity

theorem rad3_L1 {M:ℝ}(Mp:0<M):Integrable (rad 3 M):=by
  apply Integrable.of_integral_ne_zero
  rw [mass3 Mp];positivity

theorem norm_rad3 {M:ℝ}(Mp:0<M)(x:V):‖x‖^2*rad 3 M x=rad 2 M x-M*rad 3 M x:=by
  unfold rad
  norm_num [rpow_neg_eq_inv_rpow]
  have h:0<‖x‖^2+M:=by positivity
  field_simp [h.ne'];ring

theorem norm_rad3_L1 {M:ℝ}(Mp:0<M):Integrable (fun x:V=>‖x‖^2*rad 3 M x):=
  ((rad2_L1 Mp).sub ((rad3_L1 Mp).const_mul M)).congr
    (.of_forall fun x=>(norm_rad3 Mp x).symm)

theorem norm_moment {M:ℝ}(Mp:0<M):(∫x:V,‖x‖^2*rad 3 M x)=3*π^2/(4*sqrt M):=by
  simp_rw [norm_rad3 Mp]
  rw [integral_sub (rad2_L1 Mp) ((rad3_L1 Mp).const_mul M),integral_const_mul,mass2 Mp,mass3 Mp]
  field_simp [(sqrt_pos.mpr Mp).ne',Mp.ne'] <;>ring

theorem coordinate_bound(x:V)(i:I):x i^2≤‖x‖^2:=by
  rw [EuclideanSpace.real_norm_sq_eq]
  exact single_le_sum (f:=fun j=>x j^2) (fun j _=>sq_nonneg _) (mem_univ i)

theorem coordinate_L1 {M:ℝ}(Mp:0<M)(i:I):Integrable (fun x:V=>x i^2*rad 3 M x):=by
  apply (norm_rad3_L1 Mp).mono' (by unfold rad;fun_prop)
  filter_upwards with x
  rw [Real.norm_of_nonneg (by unfold rad;positivity)]
  exact mul_le_mul_of_nonneg_right (coordinate_bound x i) (by unfold rad;positivity)

def rotateCoords(e:Equiv.Perm I):V≃ᵐ V:=
  ((MeasurableEquiv.toLp 2 (I→ℝ)).symm.trans (MeasurableEquiv.piCongrLeft (fun _:I=>ℝ) e)).trans
    (MeasurableEquiv.toLp 2 (I→ℝ))
theorem perm_volume(e:Equiv.Perm I):MeasurePreserving (rotateCoords e) volume volume:=by
  unfold rotateCoords
  exact (PiLp.volume_preserving_toLp I).comp
    ((volume_measurePreserving_piCongrLeft (fun _:I=>ℝ) e).comp (PiLp.volume_preserving_ofLp I))
theorem perm_entry(e:Equiv.Perm I)(x:V)(i:I):rotateCoords e x (e i)=x i:=by
  simp [rotateCoords,MeasurableEquiv.piCongrLeft]
theorem perm_norm(e:Equiv.Perm I)(x:V):‖rotateCoords e x‖^2=‖x‖^2:=by
  simp only [EuclideanSpace.real_norm_sq_eq]
  rw [←Equiv.sum_comp e];simp only [perm_entry]

theorem coordinate_equal(M:ℝ)(i j:I):
    (∫x:V,x i^2*rad 3 M x)=∫x:V,x j^2*rad 3 M x:=by
  let e:Equiv.Perm I:=Equiv.swap i j
  have H:=(perm_volume e).integral_comp' (fun x:V=>x j^2*rad 3 M x)
  have E(x:V):rotateCoords e x j^2*rad 3 M (rotateCoords e x)=x i^2*rad 3 M x:=by
    rw [←show e i=j from Equiv.swap_apply_left i j,perm_entry]
    unfold rad;rw [perm_norm]
  simp_rw [E] at H
  exact H

theorem coordinate_moment {M:ℝ}(Mp:0<M)(i:I):(∫x:V,x i^2*rad 3 M x)=π^2/(4*sqrt M):=by
  have E:(∫x:V,‖x‖^2*rad 3 M x)=∑j:I,∫x:V,x j^2*rad 3 M x:=by
    simp_rw [EuclideanSpace.real_norm_sq_eq,sum_mul]
    rw [integral_finsetSum _ (fun j _=>coordinate_L1 Mp j)]
  simp_rw [coordinate_equal M _ i] at E
  rw [norm_moment Mp,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at E
  rw [show 3*π^2/(4*sqrt M)=3*(π^2/(4*sqrt M)) by ring] at E
  norm_num at E
  linarith

theorem measured_rho_moment {M:ℝ}(Mp:0<M):(∫x:V,rho x*rad 3 M x)=π^2/(2*sqrt M):=by
  simp_rw [rho,add_mul]
  rw [integral_add (coordinate_L1 Mp 0) (coordinate_L1 Mp 1),coordinate_moment Mp,coordinate_moment Mp]
  ring

#print axioms measured_rho_moment
#print axioms norm_rad3_L1
end AdS5CFT4.Moduli.DyonAngular
