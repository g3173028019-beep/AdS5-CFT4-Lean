import AdS5CFT4.Localization.N1StarD5Potential
/-! # True classical N=1* one-coordinate wall Bogomolny algebra
Use the original finite matrix F/D energy and the physical
kinetic coefficient 2/gYM², F coefficient 4/gYM² supplied by
the classical PS Lagrangian. No quantum exact wall spectrum.
Select the phase that descends the real superpotential from
the zero vacuum to the rank-k irreducible fuzzy vacuum.
The actual coordinate derivative is verified separately.
-/
noncomputable section
open Finset Matrix Complex Real
open scoped ComplexConjugate
namespace AdS5CFT4.Localization.N1StarWall
open RankJumpNahm
open N1StarPotential (F W energy)
open BetaSuperpotential (norm2 D)
open N1StarD5Potential (norm_scale spin_norm)
variable {k:ℕ}
abbrev M:=RankJumpNahm.M k

theorem scalar_square(s:ℝ)(a b:ℂ):
    Complex.normSq (a+(s:ℂ)*conj b)=
      Complex.normSq a+s^2*Complex.normSq b+2*s*(a*b).re:=by
  rw [Complex.normSq_add,Complex.normSq_mul,Complex.normSq_ofReal,Complex.normSq_conj,map_mul,Complex.conj_ofReal,Complex.conj_conj]
  simp [Complex.mul_re,Complex.mul_im] <;>ring
theorem matrix_square(s:ℝ)(A B:RankJumpNahm.M k):
    norm2 (A+(s:ℂ)•Bᴴ)=norm2 A+s^2*norm2 B+2*s*(trace (A*B)).re:=by
  unfold norm2
  simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.conjTranspose_apply]
  change (∑i:Fin k,∑j:Fin k,Complex.normSq (A i j+(s:ℂ)*conj (B j i)))=_
  simp_rw [scalar_square,sum_add_distrib,←mul_sum]
  have H:(∑i:Fin k,∑j:Fin k,Complex.normSq (B j i))=∑i:Fin k,∑j:Fin k,Complex.normSq (B i j):=sum_comm
  rw [H]
  have T:(trace (A*B)).re=∑i:Fin k,∑j:Fin k,(A i j*B j i).re:=by
    simp [trace,Matrix.mul_apply,Complex.re_sum]
  rw [T]
def kin(Xp Yp Zp:RankJumpNahm.M k):ℝ:=norm2 Xp+norm2 Yp+norm2 Zp
def flux(c:ℂ)(X Y Z Xp Yp Zp:RankJumpNahm.M k):ℝ:=
  (trace (Xp*F c X Y Z)+trace (Yp*F c Y Z X)+trace (Zp*F c Z X Y)).re
def Ewall(g:ℝ)(c:ℂ)(X Y Z Xp Yp Zp:RankJumpNahm.M k):ℝ:=
  (2/g^2)*kin Xp Yp Zp+(4/g^2)*energy c X Y Z
def gradSq(c:ℂ)(X Y Z Xp Yp Zp:RankJumpNahm.M k):ℝ:=
  norm2 (Xp+(Real.sqrt (2:ℝ):ℂ)•(F c X Y Z)ᴴ)+
  norm2 (Yp+(Real.sqrt (2:ℝ):ℂ)•(F c Y Z X)ᴴ)+
  norm2 (Zp+(Real.sqrt (2:ℝ):ℂ)•(F c Z X Y)ᴴ)
theorem actual_wall_square(g:ℝ)(c:ℂ)(X Y Z Xp Yp Zp:RankJumpNahm.M k):
    Ewall g c X Y Z Xp Yp Zp=(2/g^2)*gradSq c X Y Z Xp Yp Zp+
    (4/g^2)*norm2 (D X Y Z)-(4*Real.sqrt 2/g^2)*flux c X Y Z Xp Yp Zp:=by
  unfold Ewall gradSq flux kin energy
  simp_rw [matrix_square,sq_sqrt (by norm_num : 0≤(2:ℝ)),Complex.add_re]
  ring
theorem pointwise_bound{g:ℝ}(G:0<g)(c:ℂ)(X Y Z Xp Yp Zp:RankJumpNahm.M k):
    -(4*Real.sqrt 2/g^2)*flux c X Y Z Xp Yp Zp≤Ewall g c X Y Z Xp Yp Zp:=by
  rw [actual_wall_square]
  have H:0≤gradSq c X Y Z Xp Yp Zp:=by
    unfold gradSq
    exact add_nonneg (add_nonneg (BetaSuperpotential.norm_nonneg _) (BetaSuperpotential.norm_nonneg _)) (BetaSuperpotential.norm_nonneg _)
  have J:=BetaSuperpotential.norm_nonneg (D X Y Z)
  linarith [mul_nonneg (show 0≤2/g^2 by positivity) H,mul_nonneg (show 0≤4/g^2 by positivity) J]

def ray(c f:ℝ)(T:RankJumpNahm.M k):RankJumpNahm.M k:=(Complex.I*((c*f:ℝ):ℂ))•T
theorem ray_F(c f:ℝ){T U V:RankJumpNahm.M k}(H:RankJumpNahm.comm U V=Complex.I•T):
    F (c:ℂ) (ray c f T) (ray c f U) (ray c f V)=
      (Complex.I*((c^2*f*(1-f):ℝ):ℂ))•T:=by
  unfold ray
  change F (c:ℂ) (N1StarD5Potential.scale _ T) (N1StarD5Potential.scale _ U) (N1StarD5Potential.scale _ V)=_
  rw [N1StarD5Potential.scaled_F _ _ H]
  congr 1
  push_cast
  have Q:Complex.I^3= -Complex.I:=by rw [pow_succ,Complex.I_sq];ring
  ring_nf
  rw [Q]
  ring
theorem ray_norm(c f:ℝ)(T:RankJumpNahm.M k):
    norm2 (ray c f T)=c^2*f^2*norm2 T:=by
  unfold ray
  rw [norm_scale,Complex.normSq_mul]
  simp only [Complex.normSq_I,one_mul,Complex.normSq_ofReal]
  ring
theorem ray_D(k:ℕ)(c f:ℝ):D (ray c f (X k)) (ray c f (Y k)) (ray c f (Z k))=0:=by
  unfold D ray
  have H(T:RankJumpNahm.M k)(H:T.IsHermitian):
    BetaSuperpotential.comm ((Complex.I*((c*f:ℝ):ℂ))•T) (((Complex.I*((c*f:ℝ):ℂ))•T)ᴴ)=0:=
      N1StarD5Potential.scaled_D _ H
  rw [H _ (hermitianX k),H _ (hermitianY k),H _ (hermitianZ k)];simp
theorem ray_gradient(c f:ℝ){T U V:RankJumpNahm.M k}(TH:T.IsHermitian)
    (H:RankJumpNahm.comm U V=Complex.I•T):
    ray c (Real.sqrt 2*c*f*(1-f)) T+(Real.sqrt (2:ℝ):ℂ)•(F (c:ℂ) (ray c f T) (ray c f U) (ray c f V))ᴴ=0:=by
  rw [ray_F c f H]
  unfold ray
  rw [Matrix.conjTranspose_smul,TH.eq,smul_smul,←add_smul]
  have E:Complex.I*((c*(Real.sqrt 2*c*f*(1-f)):ℝ):ℂ)+
      ((Real.sqrt 2:ℝ):ℂ)*star (Complex.I*((c^2*f*(1-f):ℝ):ℂ))=0:=by
    change _ + _*conj (Complex.I*((c^2*f*(1-f):ℝ):ℂ))=0
    rw [map_mul,Complex.conj_I,Complex.conj_ofReal]
    push_cast
    ring
  rw [E,zero_smul]
#print axioms actual_wall_square
#print axioms pointwise_bound
#print axioms ray_F
#print axioms ray_gradient
end AdS5CFT4.Localization.N1StarWall
