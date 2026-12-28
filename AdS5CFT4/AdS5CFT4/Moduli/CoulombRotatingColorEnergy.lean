import AdS5CFT4.Moduli.CoulombHessian
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
noncomputable section
namespace AdS5CFT4.Moduli.RotatingColor
open Matrix Finset Real
open scoped Matrix BigOperators
abbrev P:=Fin 3×Fin 2
abbrev C:=Color 2
abbrev Amp:=P→ℝ
def ix : P ≃ Fin 6 := finProdFinEquiv
-- Actual Pauli matrices divided by two, in the original rescaled scalar convention.
def col (x y z:ℝ):C:=!![(z:ℂ)/2,((x:ℂ)-Complex.I*(y:ℂ))/2;((x:ℂ)+Complex.I*(y:ℂ))/2,-(z:ℂ)/2]
lemma col_H (x y z:ℝ):(col x y z).IsHermitian:=by
 unfold Matrix.IsHermitian;ext i j;fin_cases i <;>fin_cases j <;>
  simp [col,Matrix.conjTranspose_apply,Complex.star_def,Complex.conj_I] <;>ring
lemma col_trace (x y z:ℝ):(col x y z).trace=0:=by
 simp [col,Matrix.trace,Matrix.diag,Fin.sum_univ_two];ring
lemma col_norm (x y z:ℝ):frobeniusSq (col x y z)=(x^2+y^2+z^2)/2:=by
 norm_num [col,frobeniusSq,Fin.sum_univ_two,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im] <;>ring
lemma col_bracket_norm (x y z a b c:ℝ):
 frobeniusSq (bracket (col x y z) (col a b c))=
 ((y*c-z*b)^2+(z*a-x*c)^2+(x*b-y*a)^2)/2:=by
 norm_num [col,bracket,frobeniusSq,Matrix.mul_apply,Fin.sum_univ_two,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im,Complex.div_re,Complex.div_im] <;>ring

def axis (θ:ℝ)(i:Fin 3):C:=if i=0 then col 1 0 0 else if i=1 then col (sin θ) (cos θ) 0 else col 0 0 1
lemma axis_H (θ:ℝ)(i:Fin 3):(axis θ i).IsHermitian:=by
 unfold axis; split_ifs <;> apply col_H
lemma axis_trace (θ:ℝ)(i:Fin 3):(axis θ i).trace=0:=by
 unfold axis; split_ifs <;> apply col_trace
lemma axis_norm (θ:ℝ)(i:Fin 3):frobeniusSq (axis θ i)=1/2:=by
 fin_cases i <;>norm_num [axis,col_norm] <;>nlinarith [Real.sin_sq_add_cos_sq θ]
def pair (θ:ℝ)(i j:Fin 3):ℝ:=if i=j then 0 else if (i=0 ∧ j=1)∨(i=1 ∧ j=0) then cos θ^2/2 else 1/2
lemma axis_pair (θ:ℝ)(i j:Fin 3):frobeniusSq (bracket (axis θ i) (axis θ j))=pair θ i j:=by
 fin_cases i <;>fin_cases j <;>norm_num [axis,pair,col_bracket_norm] <;>nlinarith [Real.sin_sq_add_cos_sq θ]
lemma axis_sq_trace (θ:ℝ)(i:Fin 3):(axis θ i*axis θ i).trace=(1/2:ℂ):=by
 have H:=trace_adjoint_mul_self (axis θ i)
 rw [(axis_H θ i).eq,axis_norm] at H
 simpa using H

def field (θ:ℝ)(u:Amp):Scalars 2:=fun I=> (u (ix.symm I):ℂ) • axis θ (ix.symm I).1
@[simp] lemma field_on (θ:ℝ)(u:Amp)(p:P):field θ u (ix p)=(u p:ℂ)•axis θ p.1:=by simp [field]
lemma field_H (θ:ℝ)(u:Amp):HermitianScalars (field θ u):=fun I=>(axis_H θ _).smul (by simp [IsSelfAdjoint])
lemma field_trace (θ:ℝ)(u:Amp)(I:Fin 6):(field θ u I).trace=0:=by simp [field,Matrix.trace_smul,axis_trace]
lemma bracket_scale (a b:ℝ)(A B:C):
 bracket ((a:ℂ)•A) ((b:ℂ)•B)=((a*b:ℝ):ℂ)•bracket A B:=by
 simp only [bracket,smul_mul_assoc,mul_smul_comm,smul_smul,Complex.ofReal_mul,smul_sub]
 module
lemma actual_Gauss (θ:ℝ)(u v:Amp):
 (∑I:Fin 6,bracket (field θ u I) (field θ v I))=0:=by
 apply sum_eq_zero
 intro I _
 unfold field
 rw [bracket_scale]
 simp [bracket]

def radSq (u:Amp)(i:Fin 3):ℝ:=u (i,0)^2+u (i,1)^2
def kinetic(g θ:ℝ)(v:Amp):ℝ:=(∑I:Fin 6,frobeniusSq (field θ v I))/(2*g^2)
def energy(g θ:ℝ)(u v:Amp):ℝ:=kinetic g θ v+scalarPotential g (field θ u)
lemma actual_kinetic {g:ℝ}(gp:0<g)(θ:ℝ)(v:Amp):
 kinetic g θ v=(∑i:Fin 3,radSq v i)/(4*g^2):=by
 unfold kinetic
 rw [←Equiv.sum_comp ix (fun I:Fin 6=>frobeniusSq (field θ v I))]
 simp_rw [field_on,frobeniusSq_real_smul,axis_norm]
 rw [Fintype.sum_prod_type]
 simp only [Fin.sum_univ_two,Fin.sum_univ_succ,radSq]
 field_simp [gp.ne'] <;> simp only [show (Fin.succ (0:Fin 1):Fin 2)=1 by decide] <;> ring
lemma actual_potential (g θ:ℝ)(u:Amp):
 scalarPotential g (field θ u)=
 (radSq u 0*radSq u 1*cos θ^2+radSq u 0*radSq u 2+radSq u 1*radSq u 2)/(4*g^2):=by
 rw [scalarPotential_eq_HS g (field_H θ u)]
 have H:(∑I:Fin 6,∑J:Fin 6,frobeniusSq (bracket (field θ u I) (field θ u J)))=
   ∑p:P,∑q:P,(u p*u q)^2*pair θ p.1 q.1:=by
  rw [←Equiv.sum_comp ix (fun I:Fin 6=>∑J:Fin 6,frobeniusSq (bracket (field θ u I) (field θ u J)))]
  apply sum_congr rfl
  intro p _
  rw [←Equiv.sum_comp ix (fun J:Fin 6=>frobeniusSq (bracket (field θ u (ix p)) (field θ u J)))]
  simp_rw [field_on,bracket_scale,frobeniusSq_real_smul,axis_pair]
 rw [H]
 have S:(∑p:P,∑q:P,(u p*u q)^2*pair θ p.1 q.1)=
   radSq u 0*radSq u 1*cos θ^2+radSq u 0*radSq u 2+radSq u 1*radSq u 2:=by
  simp only [Fintype.sum_prod_type]
  norm_num [Fin.sum_univ_succ,Fin.sum_univ_two,pair,radSq] <;>ring
 rw [S]
 simp only [div_eq_mul_inv]
 ring

def Rcharge(g θ:ℝ)(u v:Amp)(i:Fin 3):ℝ:=
 (Matrix.trace (field θ u (ix (i,0))*field θ v (ix (i,1))-field θ u (ix (i,1))*field θ v (ix (i,0)))).re/g^2
lemma actual_Rcharge (g θ:ℝ)(u v:Amp)(i:Fin 3):Rcharge g θ u v i=(u (i,0)*v (i,1)-u (i,1)*v (i,0))/(2*g^2):=by
 unfold Rcharge
 simp only [field_on,smul_mul_assoc,mul_smul_comm,smul_smul,Matrix.trace_sub,Matrix.trace_smul,axis_sq_trace,smul_eq_mul,Complex.sub_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
 norm_num
 by_cases H:g=0
 · simp [H]
 · field_simp [H] <;>ring

theorem true_same_charge_tilt {g:ℝ}(gp:0<g)(θ:ℝ)(u v:Amp):
 (∀i:Fin 3,Rcharge g θ u v i=Rcharge g 0 u v i) ∧
 (∑I:Fin 6,bracket (field θ u I) (field θ v I))=0 ∧
 energy g θ u v=energy g 0 u v-radSq u 0*radSq u 1*sin θ^2/(4*g^2):=by
 refine ⟨fun i=>by rw [actual_Rcharge,actual_Rcharge],actual_Gauss θ u v,?_⟩
 simp only [energy,actual_kinetic gp,actual_potential,Real.cos_zero,one_pow,mul_one]
 rw [show cos θ^2=1-sin θ^2 by linarith [Real.sin_sq_add_cos_sq θ]]
 ring

theorem true_negative_color_direction {g θ:ℝ}(gp:0<g)(u v:Amp)
 (h0:0<radSq u 0)(h1:0<radSq u 1)(hs:sin θ≠0):
 energy g θ u v<energy g 0 u v:=by
 rw [(true_same_charge_tilt gp θ u v).2.2]
 exact sub_lt_self _ (div_pos (mul_pos (mul_pos h0 h1) (sq_pos_of_ne_zero hs)) (by positivity))
#print axioms actual_Gauss
#print axioms actual_kinetic
#print axioms actual_potential
#print axioms actual_Rcharge
#print axioms true_same_charge_tilt
#print axioms true_negative_color_direction
end AdS5CFT4.Moduli.RotatingColor
