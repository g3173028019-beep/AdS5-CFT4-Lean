import AdS5CFT4.Perturbative.BESDHMExteriorSeries
import AdS5CFT4.Perturbative.BESAllPhase

/-! Actual physical-sheet DHM four-term polarization of χ.
Original sign convention of Vieira–Volin arXiv:1012.3992v2
Eq.(3.5) is χ(x+,y−)−χ(x−,y−)−χ(x+,y+)+χ(x−,y+).
Translate the charge normalization including its i powers.
No continuation through a Zhukovsky cut is attempted. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BES
open Real Complex

def exteriorCharge(xp xm:ℂ)(n:ℕ):ℂ:=
    I/((n:ℂ)+1)*((xp⁻¹)^(n+1)-(xm⁻¹)^(n+1))
def extMode(g ℓ:ℝ)(x y:ℂ)(k:ℕ×ℕ):ℂ:=
    fullDouble g ℓ (k.1+1) (k.2+1)/(x^(k.1+1)*y^(k.2+1))

def extPhase(g ℓ:ℝ)(xp xm yp ym:ℂ):ℂ:=
    exteriorDHM g ℓ xp ym-exteriorDHM g ℓ xm ym-
      exteriorDHM g ℓ xp yp+exteriorDHM g ℓ xm yp

theorem coeff_anti(g:ℝ)(n m:ℕ):allCoefficient g m n= -allCoefficient g n m:=by
  have C:Real.cos (π*((n:ℝ)-m-1)/2)= -Real.cos (π*((m:ℝ)-n-1)/2):=by
    rw [show π*((n:ℝ)-m-1)/2=-(π*((m:ℝ)-n)/2)-π/2 by ring,
      show π*((m:ℝ)-n-1)/2=π*((m:ℝ)-n)/2-π/2 by ring,Real.cos_sub,Real.cos_sub]
    simp [Real.cos_pi_div_two,Real.sin_pi_div_two,Real.sin_neg]
  have E:allKernel g m n=allKernel g n m:=by
    funext t;unfold allKernel;ring
  unfold allCoefficient
  rw [C,E]
  push_cast
  ring

theorem charge_mode_readout(g ℓ:ℝ)(xp xm yp ym:ℂ)(k:ℕ×ℕ):
    extMode g ℓ xp ym k-extMode g ℓ xm ym k-extMode g ℓ xp yp k+extMode g ℓ xm yp k=
      (allCoefficient g k.1 k.2:ℂ)*exteriorCharge xp xm k.1*exteriorCharge yp ym k.2:=by
  rcases k with ⟨n,m⟩
  have A:=unit_circle_matches_BES g ℓ n m
  rw [Complex.real_smul] at A
  push_cast at A
  have N:((n:ℂ)+1)≠0:=by exact_mod_cast (show n+1≠0 by omega)
  have M:((m:ℂ)+1)≠0:=by exact_mod_cast (show m+1≠0 by omega)
  have B:fullDouble g ℓ (n+1) (m+1)=
      (allCoefficient g n m:ℂ)/(((n:ℂ)+1)*((m:ℂ)+1)):=
    (eq_div_iff (mul_ne_zero N M)).mpr (by rw [mul_comm];exact A)
  unfold extMode exteriorCharge
  simp only [Prod.fst,Prod.snd,B,div_eq_mul_inv,mul_inv_rev,inv_pow]
  ring_nf
  rw [Complex.I_sq]
  ring

theorem actual_phase_series(g ℓ:ℝ)(xp xm yp ym:ℂ)
    (Xp:1<‖xp‖)(Xm:1<‖xm‖)(Yp:1<‖yp‖)(Ym:1<‖ym‖):
    HasSum (fun k:ℕ×ℕ=>(allCoefficient g k.1 k.2:ℂ)*
      exteriorCharge xp xm k.1*exteriorCharge yp ym k.2) (extPhase g ℓ xp xm yp ym):=by
  have H₁:HasSum (extMode g ℓ xp ym) (exteriorDHM g ℓ xp ym):=actual_exterior_full_series g ℓ xp ym Xp Ym
  have H₂:HasSum (extMode g ℓ xm ym) (exteriorDHM g ℓ xm ym):=actual_exterior_full_series g ℓ xm ym Xm Ym
  have H₃:HasSum (extMode g ℓ xp yp) (exteriorDHM g ℓ xp yp):=actual_exterior_full_series g ℓ xp yp Xp Yp
  have H₄:HasSum (extMode g ℓ xm yp) (exteriorDHM g ℓ xm yp):=actual_exterior_full_series g ℓ xm yp Xm Yp
  have H:HasSum (fun k:ℕ×ℕ=>extMode g ℓ xp ym k-extMode g ℓ xm ym k-
    extMode g ℓ xp yp k+extMode g ℓ xm yp k) _:=((H₁.sub H₂).sub H₃).add H₄
  simp_rw [charge_mode_readout] at H
  exact H

theorem extCharge_physical(g p:ℝ)(n:ℕ):
    exteriorCharge (invPlus g p)⁻¹ (invMinus g p)⁻¹ n=(chargeReal g p n:ℂ):=by
  rw [←allCharge_actual]
  unfold exteriorCharge chargeC
  push_cast
  simp

theorem physical_exterior_norm(g p:ℝ)(N:0 < |amplitude g p|):
    1<‖(invPlus g p)⁻¹‖∧1<‖(invMinus g p)⁻¹‖:=by
  rw [norm_inv,norm_inv,invPlus_modulus,invMinus_modulus]
  constructor <;>exact (one_lt_inv₀ N).mpr (amplitude_abs_lt_one _ _)

def fullChargeTerm(g p q:ℝ)(k:ℕ×ℕ):ℝ:=
    allCoefficient g k.1 k.2*chargeReal g p k.1*chargeReal g q k.2

theorem paired_terms(g p q:ℝ)(k:ℕ×ℕ):
    fullChargeTerm g p q k+fullChargeTerm g p q k.swap=
      allTerm g p q k+allTerm g p q k.swap:=by
  rcases k with ⟨n,m⟩
  unfold fullChargeTerm allTerm chargeWedge
  simp only [Prod.fst,Prod.snd,Prod.swap]
  obtain H|H|H:=lt_trichotomy n m
  · rw [if_pos H,if_neg (by omega:¬m<n),coeff_anti g n m]
    ring
  · subst m
    simp only [lt_irrefl,if_false,add_zero]
    have C:=coeff_anti g n n
    have D:allCoefficient g n n=0:=by linarith
    simp [D]
  · rw [if_neg (by omega:¬n<m),if_pos H,coeff_anti g m n]
    ring

set_option backward.isDefEq.respectTransparency false in
private theorem swapDoubleSumEq(u v:ℕ×ℕ→ℝ)(U:Summable u)(V:Summable v)
    (P:∀k,u k+u k.swap=v k+v k.swap):
    (∑'k,u k)=(∑'k,v k):=by
  let e:=Equiv.prodComm ℕ ℕ
  have Us:Summable (fun k:ℕ×ℕ=>u (e k)):=e.summable_iff.mpr U
  have Vs:Summable (fun k:ℕ×ℕ=>v (e k)):=e.summable_iff.mpr V
  have E:(∑'k:ℕ×ℕ,(u k+u (e k)))=(∑'k:ℕ×ℕ,(v k+v (e k))):=
    tsum_congr P
  rw [U.tsum_add Us,V.tsum_add Vs,e.tsum_eq u,e.tsum_eq v] at E
  linarith

theorem fullCharge_sum_eq(g p q:ℝ)(U:Summable (fullChargeTerm g p q)):
    (∑'k:ℕ×ℕ,fullChargeTerm g p q k)=theta g p q:=
  swapDoubleSumEq _ _ U (allPhase_summable g p q) (paired_terms g p q)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem actual_physical_DHM(g ℓ p q:ℝ)(P:0 < |amplitude g p|)(Q:0 < |amplitude g q|):
    extPhase g ℓ (invPlus g p)⁻¹ (invMinus g p)⁻¹
      (invPlus g q)⁻¹ (invMinus g q)⁻¹=(theta g p q:ℂ):=by
  have X:=physical_exterior_norm g p P
  have Y:=physical_exterior_norm g q Q
  have H:=actual_phase_series g ℓ (invPlus g p)⁻¹ (invMinus g p)⁻¹
    (invPlus g q)⁻¹ (invMinus g q)⁻¹ X.1 X.2 Y.1 Y.2
  simp_rw [extCharge_physical,←Complex.ofReal_mul] at H
  change HasSum (fun k:ℕ×ℕ=>(fullChargeTerm g p q k:ℂ)) _ at H
  have U:Summable (fullChargeTerm g p q):=Complex.summable_ofReal.mp H.summable
  have F:=fullCharge_sum_eq g p q U
  have E:HasSum (fullChargeTerm g p q) (theta g p q):=F ▸ U.hasSum
  exact H.unique (Complex.hasSum_ofReal.mpr E)

#print axioms charge_mode_readout
#print axioms actual_physical_DHM
end AdS5CFT4.Perturbative.BES
