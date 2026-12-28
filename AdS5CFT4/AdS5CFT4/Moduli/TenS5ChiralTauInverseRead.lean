import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic
noncomputable section
namespace AdS5CFT4.Moduli.ChiralTauInverseRead
open Matrix Finset Complex Real
open scoped Matrix BigOperators
abbrev M2:=Matrix (Fin 2) (Fin 2) ℝ
variable {ι J:Type*}[Fintype ι][Fintype J][DecidableEq ι][DecidableEq J]
/-- Standard symmetric coset tangent has just offdiagonal blocks.
 The quadratic block in exp(−X)=1−X+X²/2+... is actual X²/2. -/
lemma actual_block_square (R:Matrix ι (J×Fin 2) ℝ):
 (fromBlocks 0 R Rᵀ 0)*(fromBlocks 0 R Rᵀ 0)=fromBlocks (R*Rᵀ) 0 0 (Rᵀ*R):=by
 rw [fromBlocks_multiply];simp
-- J carries the ambient Y index and ι the ordered antisymmetric ab slots.
def radial(R:Matrix ι (J×Fin 2) ℝ)(Y:J→ℝ)(α:Fin 2)(i:ι):ℝ:=∑j:J,R i (j,α)*Y j
def invQuad(R:Matrix ι (J×Fin 2) ℝ)(Y:J→ℝ):M2:=fun α β=>
 (∑j:J,∑k:J,Y j*Y k*(Rᵀ*R) (j,α) (k,β))/2
lemma actual_inv_contract(R:Matrix ι (J×Fin 2) ℝ)(Y:J→ℝ)(α β:Fin 2):
 invQuad R Y α β=(∑i:ι,radial R Y α i*radial R Y β i)/2:=by
 unfold invQuad radial
 congr 1
 calc
  _= ∑j:J,∑k:J,∑i:ι,Y j*Y k*(R i (j,α)*R i (k,β)):=by simp_rw [Matrix.mul_apply,Matrix.transpose_apply,mul_sum]
  _=∑i:ι,∑j:J,∑k:J,Y j*Y k*(R i (j,α)*R i (k,β)):=by
    have E(j:J):(∑k:J,∑i:ι,Y j*Y k*(R i (j,α)*R i (k,β)))=∑i:ι,∑k:J,Y j*Y k*(R i (j,α)*R i (k,β)):=sum_comm
    simp_rw [E];rw[sum_comm]
  _=_:=by apply sum_congr rfl;intro i _;rw [sum_mul];apply sum_congr rfl;intro j _;rw [mul_sum];apply sum_congr rfl;intro k _;ring
/-- Physical read from inverse m at τ=i, not lower metric m.
 The trace drops automatically. -/
def read(H:M2):ℂ:=(H 0 1:ℂ)+I*((H 0 0-H 1 1:ℝ):ℂ)/2
lemma actual_warp_drops(H:M2)(w:ℝ):read (H+w • 1)=read H:=by
 norm_num [read,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply] <;>push_cast <;>ring
/-- BHS (5.4) inverse along B=t(y+i x)/2. -/
def cayleyInv(x y t:ℝ):M2:=!![(1+t*y+t^2*(x^2+y^2)/4)/(1-t^2*((x^2+y^2)/4)),t*x/(1-t^2*((x^2+y^2)/4));
 t*x/(1-t^2*((x^2+y^2)/4)),(1-t*y+t^2*(x^2+y^2)/4)/(1-t^2*((x^2+y^2)/4))]
lemma actual_cayley_jet (x y:ℝ):
 HasDerivAt (fun t=>cayleyInv x y t 0 1) x 0 ∧
 HasDerivAt (fun t=>(cayleyInv x y t 0 0-cayleyInv x y t 1 1)/2) y 0:=by
 have D:=(((hasDerivAt_pow 2 (0:ℝ)).mul_const ((x^2+y^2)/4)).const_sub 1)
 have nz:1-(0:ℝ)^2*((x^2+y^2)/4)≠0:=by norm_num
 constructor
 · change HasDerivAt (fun t:ℝ=>t*x/(1-t^2*((x^2+y^2)/4))) x 0
   apply (((hasDerivAt_id' (0:ℝ)).mul_const x).div D nz).congr_deriv;norm_num
 · have E:(fun t=>(cayleyInv x y t 0 0-cayleyInv x y t 1 1)/2)=fun t=>t*y/(1-t^2*((x^2+y^2)/4)):=by
     funext t;norm_num [cayleyInv];ring
   rw [E]
   apply (((hasDerivAt_id' (0:ℝ)).mul_const y).div D nz).congr_deriv;norm_num
/-- Actual complex internal potential in physical doublet basis,
 at L=1: C¹=√2 r_1, C²=−√2 r_0. -/
def complexC(R:Matrix ι (J×Fin 2) ℝ)(Y:J→ℝ)(i:ι):ℂ:=
 ((sqrt 2*radial R Y 1 i:ℝ):ℂ)-I*((-sqrt 2*radial R Y 0 i:ℝ):ℂ)
def complexPair(R:Matrix ι (J×Fin 2) ℝ)(Y:J→ℝ):ℂ:= (∑i:ι,(complexC R Y i)^2)/2
lemma actual_point_read(u v:ℝ):
 (u:ℂ)*v/2+I*((u:ℂ)^2-(v:ℂ)^2)/4=
 -I/8*((((sqrt 2*v:ℝ):ℂ))-I*((-sqrt 2*u:ℝ):ℂ))^2:=by
 have S:((sqrt 2:ℝ):ℂ)^2=2:=by exact_mod_cast (sq_sqrt (by norm_num:0≤(2:ℝ)))
 push_cast
 rw [show ((sqrt 2:ℝ):ℂ)*(v:ℂ)-I*(-((sqrt 2:ℝ):ℂ)*(u:ℂ))=((sqrt 2:ℝ):ℂ)*((v:ℂ)+I*(u:ℂ)) by ring,mul_pow,S]
 ring_nf
 simp [Complex.I_sq] <;>ring
/-- Nonlinear tracefree τ read of the actual E6 quadratic block.
 This equals the independent original ten-dimensional EOM solution
 −i ⟨C,C⟩/4 at radius one. -/
theorem actual_e6_tau_read(R:Matrix ι (J×Fin 2) ℝ)(Y:J→ℝ):
 read (invQuad R Y)= -I/4*complexPair R Y:=by
 unfold read complexPair
 simp only [actual_inv_contract]
 push_cast
 calc
  _ = (∑ i : ι, ((radial R Y 0 i:ℂ)*radial R Y 1 i/2+I*((radial R Y 0 i:ℂ)^2-(radial R Y 1 i:ℂ)^2)/4)) := by
   simp only [sum_add_distrib, ←sum_div, ←mul_sum, sum_sub_distrib, pow_two]
   ring
  _ = _ := by
   simp_rw [actual_point_read, ←mul_sum, complexC]
   ring
#print axioms actual_block_square
#print axioms actual_inv_contract
#print axioms actual_warp_drops
#print axioms actual_cayley_jet
#print axioms actual_e6_tau_read
end AdS5CFT4.Moduli.ChiralTauInverseRead
