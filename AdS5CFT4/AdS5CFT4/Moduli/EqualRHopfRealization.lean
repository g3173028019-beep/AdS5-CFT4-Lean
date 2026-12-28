import AdS5CFT4.Moduli.EqualRHopfParity
import AdS5CFT4.Moduli.EqualRHopfHarmonic
/-! Every permitted charge k,k−2,...,−k is realized by an actual
nonzero degree-k ambient harmonic, taking holomorphic power in one
complex plane and antiholomorphic power in another. The separated
planes give a vanishing cross Laplacian. This is a genuine S5 mode
construction, not a degeneracy table or a claim of all interacting
SYM representations. -/
noncomputable section
namespace AdS5CFT4.Moduli.EqualR.HopfWave
open AdS5CFT4.Protected
open MvPolynomial Complex Finset
open scoped BigOperators
open KK.Polarization (lap dlap)
open AdS4CFT3.AngularCasimir (planeRotation)

def zp:P:=X 0+C I*X 1
def zm:P:=X 2+C (-I)*X 3
def up:Axis→ℂ:=![1,I,0,0,0,0]
def um:Axis→ℂ:=![0,0,1,-I,0,0]
theorem derivative_zp(i:Axis):pderiv i zp=C (up i):=by
  fin_cases i <;>simp [zp,up,pderiv_C_mul,pderiv_X,Pi.single_apply]
theorem derivative_zm(i:Axis):pderiv i zm=C (um i):=by
  fin_cases i <;>simp [zm,um,pderiv_C_mul,pderiv_X,Pi.single_apply]
theorem polar_null_plus:(∑i:Axis,(C (up i):P)^2)=0:=by
  have h:(C I:P)^2= -1:=by rw [←map_pow,I_sq];simp
  simp [up,Fin.sum_univ_succ,h]
theorem polar_null_minus:(∑i:Axis,(C (um i):P)^2)=0:=by
  have h:(C I:P)^2= -1:=by rw [←map_pow,I_sq];simp
  simp [um,Fin.sum_univ_succ,h]

theorem linear_power_second(z:P)(u:Axis→ℂ)(d:∀i,pderiv i z=C (u i))(i:Axis)(k:ℕ):
    pderiv i (pderiv i (z^(k+2)))=
       (C ((k:ℂ)+2)*C ((k:ℂ)+1)*z^k)*(C (u i):P)^2:=by
  have fst(n:ℕ):pderiv i (z^(n+1))=C ((n:ℂ)+1)*z^n*C (u i):=by
    rw [pderiv_pow,d];simp
  rw [fst,pderiv_mul,pderiv_C,pderiv_C_mul,fst]
  push_cast;ring

theorem null_power_harmonic(z:P)(u:Axis→ℂ)(d:∀i,pderiv i z=C (u i))
    (n:(∑i:Axis,(C (u i):P)^2)=0)(k:ℕ):lap (z^k)=0:=by
  rw [dlap]
  match k with
  | 0=>simp [pderiv_one]
  | 1=>simp [d,pderiv_C]
  | k+2=>simp only [linear_power_second z u d,←mul_sum,n,mul_zero]

theorem lap_product(p q:P):
    lap (p*q)=lap p*q+2*(∑i:Axis,pderiv i p*pderiv i q)+p*lap q:=by
  have e(i:Axis):pderiv i (pderiv i (p*q))=
      pderiv i (pderiv i p)*q+2*(pderiv i p*pderiv i q)+p*pderiv i (pderiv i q):=by
    simp only [pderiv_mul,map_add]
    ring
  simp_rw [dlap,e,sum_add_distrib,←sum_mul,←mul_sum]

theorem actual_cross_zero(p q:ℕ)(i:Axis):pderiv i (zp^p)*pderiv i (zm^q)=0:=by
  rw [pderiv_pow,pderiv_pow,derivative_zp,derivative_zm]
  fin_cases i <;>simp [up,um]

def mixed(p q:ℕ):P:=zp^p*zm^q
theorem mixed_harmonic(p q:ℕ):lap (mixed p q)=0:=by
  rw [mixed,lap_product,null_power_harmonic zp up derivative_zp polar_null_plus,
    null_power_harmonic zm um derivative_zm polar_null_minus]
  have h:(∑i:Axis,pderiv i (zp^p)*pderiv i (zm^q))=0:=by
    simp only [actual_cross_zero,sum_const_zero]
  rw [h];ring

theorem mixed_homogeneous(p q:ℕ):(mixed p q).IsHomogeneous (p+q):=by
  have a:zp.IsHomogeneous 1:=(isHomogeneous_X ℂ (0:Axis)).add (isHomogeneous_C_mul_X I (1:Axis))
  have b:zm.IsHomogeneous 1:=(isHomogeneous_X ℂ (2:Axis)).add (isHomogeneous_C_mul_X (-I) (3:Axis))
  simpa [mixed] using (a.pow p).mul (b.pow q)
theorem mixed_nonzero(p q:ℕ):mixed p q≠0:=by
  intro h
  have H:=congrArg (eval (fun i:Axis=>if i=0∨i=2 then (1:ℂ) else 0)) h
  simpa [mixed,zp,zm] using H

theorem charge_product(p q:P):chargeOp (p*q)=chargeOp p*q+p*chargeOp q:=by
  unfold chargeOp planeRotation
  simp only [pderiv_mul]
  ring
theorem charge_zp:chargeOp zp=zp:=by
  unfold chargeOp planeRotation
  simp [derivative_zp,up,zp]
  have E:(C I:P)^2= -1:=by rw [←map_pow,I_sq];simp
  ring_nf
  rw [E]
  ring
theorem charge_zm:chargeOp zm= -zm:=by
  unfold chargeOp planeRotation
  simp [derivative_zm,um,zm]
  have E:(C I:P)^2= -1:=by rw [←map_pow,I_sq];simp
  ring_nf
  rw [E]
  ring

theorem charge_power(z:P)(m:ℂ)(e:chargeOp z=C m*z)(n:ℕ):
    chargeOp (z^n)=C ((n:ℂ)*m)*z^n:=by
  induction n with
  | zero=>simp [chargeOp,planeRotation]
  | succ n ih=>
    rw [pow_succ,charge_product,ih,e]
    push_cast
    rw [show ((n:ℂ)+1)*m=(n:ℂ)*m+m by ring,map_add]
    ring

theorem mixed_charge(p q:ℕ):chargeOp (mixed p q)=C (((p:ℝ)-(q:ℝ)):ℂ)*mixed p q:=by
  rw [mixed,charge_product,charge_power zp 1 (by simpa using charge_zp),
    charge_power zm (-1) (by simpa using charge_zm)]
  push_cast
  simp only [mul_one,mul_neg, map_neg,map_sub]
  ring

theorem physical_charge_realized(p q:ℕ):∃f:P,f≠0 ∧ f.IsHomogeneous (p+q) ∧
    lap f=0 ∧ chargeOp f=C (((p:ℝ)-(q:ℝ)):ℂ)*f:=
  ⟨mixed p q,mixed_nonzero p q,mixed_homogeneous p q,mixed_harmonic p q,mixed_charge p q⟩

#print axioms mixed_harmonic
#print axioms mixed_charge
#print axioms physical_charge_realized
end AdS5CFT4.Moduli.EqualR.HopfWave
