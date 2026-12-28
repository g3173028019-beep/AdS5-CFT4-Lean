import AdS5CFT4.Moduli.CoulombRotatingColorEnergy
noncomputable section
namespace AdS5CFT4.Moduli.RotatingColor
open Matrix Finset Real
open scoped Matrix BigOperators
lemma col_dot (x y z a b c:ℝ):((col x y z)*(col a b c)).trace.re=(x*a+y*b+z*c)/2:=by
 norm_num [col,Matrix.trace,Matrix.diag,Matrix.mul_apply,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.sub_re,Complex.div_re,Complex.div_im] <;>ring
-- At t=0 the three positions are in the cosine slots, the velocities in sine slots.
def u0(r:ℝ):Amp:=fun p=>if p.2=0 then r else 0
def v0(r w:ℝ):Amp:=fun p=>if p.2=0 then 0 else r*w
def fullJ(g:ℝ)(X V:Scalars 2)(I J:Fin 6):ℝ:=(Matrix.trace (X I*V J-X J*V I)).re/g^2

theorem original_tilt_extra_charge (g θ r w:ℝ):
 fullJ g (field θ (u0 r)) (field θ (v0 r w)) (ix (0,0)) (ix (1,1))=
 r^2*w*sin θ/(2*g^2):=by
 unfold fullJ
 simp only [field_on,u0,v0,Prod.snd,Prod.fst,if_pos rfl,show (1:Fin 2)≠0 by decide,if_false,Complex.ofReal_zero,zero_smul,zero_mul,mul_zero,sub_zero,smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul,smul_eq_mul]
 try simp only [Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
 norm_num [axis,col_dot]
 by_cases h:g=0
 · simp [h]
 · field_simp [h] <;>ring
-- The dual color basis rather than equally tilted velocities is required
-- to keep the entire antisymmetric R angular momentum tensor fixed.
def dualAxis (θ:ℝ)(i:Fin 3):C:=if i=0 then col 1 (-(sin θ/cos θ)) 0 else if i=1 then col 0 (cos θ)⁻¹ 0 else col 0 0 1
lemma dual_pair {θ:ℝ}(cn:cos θ≠0)(i j:Fin 3):
 (axis θ i*dualAxis θ j).trace.re=if i=j then 1/2 else 0:=by
 fin_cases i <;>fin_cases j <;>norm_num [axis,dualAxis,col_dot] <;>field_simp [cn] <;>ring
lemma dual_norm {θ:ℝ}(cn:cos θ≠0)(i:Fin 3):
 frobeniusSq (dualAxis θ i)= (if i=2 then 1 else 1+(sin θ/cos θ)^2)/2:=by
 have H:((cos θ)⁻¹)^2=1+(sin θ/cos θ)^2:=by
  field_simp [cn]
  nlinarith [Real.sin_sq_add_cos_sq θ]
 fin_cases i <;>norm_num [dualAxis,col_norm,H] <;>ring

def dualVelocity(θ r w:ℝ):Scalars 2:=fun I=>(v0 r w (ix.symm I):ℂ)•dualAxis θ (ix.symm I).1
@[simp] lemma dual_on(θ r w:ℝ)(p:P):dualVelocity θ r w (ix p)=(v0 r w p:ℂ)•dualAxis θ p.1:=by simp [dualVelocity]
lemma scaled_dual_pair {θ:ℝ}(cn:cos θ≠0)(a b:ℝ)(i j:Fin 3):
 (((a:ℂ)•axis θ i)*((b:ℂ)•dualAxis θ j)).trace.re=a*b*(if i=j then 1/2 else 0):=by
 simp only [smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_smul,smul_eq_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,sub_zero,add_zero]
 rw [dual_pair cn]; ring

theorem actual_full_R_tensor {θ:ℝ}(cn:cos θ≠0)(g r w:ℝ)(i j:Fin 3)(p q:Fin 2):
 fullJ g (field θ (u0 r)) (dualVelocity θ r w) (ix (i,p)) (ix (j,q))=
 ((u0 r (i,p)*v0 r w (j,q)-u0 r (j,q)*v0 r w (i,p))*(if i=j then 1/2 else 0))/g^2:=by
 unfold fullJ
 simp only [Matrix.trace_sub,Complex.sub_re,field_on,dual_on,scaled_dual_pair cn]
 by_cases h:i=j
 · subst j;simp;ring
 · have H:j≠i:=Ne.symm h
   simp [h,H]

theorem actual_full_same_charge {θ:ℝ}(cn:cos θ≠0)(g r w:ℝ)(i j:Fin 3)(p q:Fin 2):
 fullJ g (field θ (u0 r)) (dualVelocity θ r w) (ix (i,p)) (ix (j,q))=
 fullJ g (field 0 (u0 r)) (dualVelocity 0 r w) (ix (i,p)) (ix (j,q)):=by
 rw [actual_full_R_tensor cn,actual_full_R_tensor (θ:=0) (by simp)]

theorem actual_dual_Gauss (θ r w:ℝ):
 (∑I:Fin 6,bracket (field θ (u0 r) I) (dualVelocity θ r w I))=0:=by
 rw [←Equiv.sum_comp ix (fun I:Fin 6=>bracket (field θ (u0 r) I) (dualVelocity θ r w I))]
 apply sum_eq_zero
 rintro ⟨i,p⟩ _
 fin_cases p <;>simp [u0,v0,bracket]

def dualK(g θ r w:ℝ):ℝ:=(∑I:Fin 6,frobeniusSq (dualVelocity θ r w I))/(2*g^2)
def dualEnergy(g θ r w:ℝ):ℝ:=dualK g θ r w+scalarPotential g (field θ (u0 r))
lemma actual_dual_K {g θ:ℝ}(gp:0<g)(cn:cos θ≠0)(r w:ℝ):
 dualK g θ r w=r^2*w^2*(3+2*(sin θ/cos θ)^2)/(4*g^2):=by
 unfold dualK
 rw [←Equiv.sum_comp ix (fun I:Fin 6=>frobeniusSq (dualVelocity θ r w I)),Fintype.sum_prod_type]
 simp_rw [dual_on,frobeniusSq_real_smul,dual_norm cn]
 norm_num [Fin.sum_univ_succ,Fin.sum_univ_two,v0]
 field_simp [gp.ne'] <;>ring
lemma initial_radSq(r:ℝ)(i:Fin 3):radSq (u0 r) i=r^2:=by simp [radSq,u0]
theorem actual_dual_energy_diff {g θ:ℝ}(gp:0<g)(cn:cos θ≠0)(r w:ℝ):
 dualEnergy g θ r w-dualEnergy g 0 r w=
 (2*r^2*w^2*(sin θ/cos θ)^2-r^4*sin θ^2)/(4*g^2):=by
 simp only [dualEnergy,actual_dual_K gp cn,actual_dual_K gp (θ:=0) (by simp),actual_potential,initial_radSq,Real.cos_zero,Real.sin_zero,zero_div,one_pow,zero_pow (by decide:2≠0),mul_zero,add_zero,mul_one]
 rw [show cos θ^2=1-sin θ^2 by linarith [Real.sin_sq_add_cos_sq θ]]
 ring
-- Equal-radius circular force balance w²=2r² supplied from original
-- homogeneous rotating solution. This is only the dual tilt family.
theorem actual_full_charge_cost {g θ r w:ℝ}(gp:0<g)(cn:cos θ≠0)(rp:0<r)(hs:sin θ≠0)(bal:w^2=2*r^2):
 dualEnergy g 0 r w<dualEnergy g θ r w:=by
 apply sub_pos.mp
 rw [actual_dual_energy_diff gp cn,bal]
 have K:cos θ^2≤1:=by nlinarith [Real.sin_sq_add_cos_sq θ,sq_nonneg (sin θ)]
 have H:sin θ^2≤(sin θ/cos θ)^2:=by
  rw [div_pow]
  exact (le_div_iff₀ (sq_pos_of_ne_zero cn)).2 (by nlinarith [mul_le_mul_of_nonneg_left K (sq_nonneg (sin θ))])
 have Pos:0<4*(sin θ/cos θ)^2-sin θ^2:=by nlinarith [sq_pos_of_ne_zero hs]
 apply div_pos _ (by positivity)
 convert mul_pos (show 0<r^4 by positivity) Pos using 1 <;>ring
#print axioms original_tilt_extra_charge
#print axioms actual_full_R_tensor
#print axioms actual_full_same_charge
#print axioms actual_dual_Gauss
#print axioms actual_dual_K
#print axioms actual_full_charge_cost
end AdS5CFT4.Moduli.RotatingColor
