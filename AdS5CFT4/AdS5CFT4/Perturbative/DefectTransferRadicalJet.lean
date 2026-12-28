import AdS5CFT4.Perturbative.DefectTransferImaginaryRoot
import AdS5CFT4.Perturbative.DefectTransferSU2BetheJet
import AdS5CFT4.Perturbative.DefectTransferTelescoping

/-! Actual x=g²→0⁺ auxiliary transfer real summands, including the
moving physical squared rapidity. At a=0 (odd k) the physical root
is a boundary value, and its fourth power is exactly x². At other
sites true right derivative follows from the square root. The actual
finite sum, not a formally postulated Taylor series, is differentiated. -/
noncomputable section
namespace AdS5CFT4.Perturbative.DefectTransfer
open Real Set Finset

theorem rad_zero(a:ℝ):rad 0 a=|a|:=by unfold rad;rw [mul_zero,add_zero,Real.sqrt_sq_eq_abs];ring

theorem rad_fourth_zero(a:ℝ):rad 0 a^4=a^4:=by rw [rad_zero,←abs_pow,abs_of_nonneg (by positivity)]

theorem rad_fourth_jet(a:ℝ):
    HasDerivWithinAt (fun x=>rad x a^4) (4*a^2) (Ici 0) 0:=by
  by_cases A:a=0
  · subst a
    have H:HasDerivAt (fun x:ℝ=>x^2) 0 0:=by
      convert (hasDerivAt_id (0:ℝ)).pow 2 using 1
      · rfl
      · norm_num
    have J:=H.hasDerivWithinAt (s:=Ici 0)
    norm_num at *
    apply J.congr_of_mem _ (by simp)
    intro x X
    unfold rad
    simp only [abs_zero,zero_pow,Ne,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
    have S:=Real.sq_sqrt (by have E:0≤x:=X;positivity:0≤4*x)
    rw [show (Real.sqrt (4*x)/2)^4=((Real.sqrt (4*x))^2/4)^2 by ring,S]
    ring
  · have A0:0 < |a|:=abs_pos.mpr A
    have H:HasDerivAt (fun x:ℝ=>a^2+4*x) 4 0:=by
      convert ((hasDerivAt_id (0:ℝ)).const_mul 4).const_add (a^2) using 1
      · rfl
      · simp
    have J:=H.sqrt (by simp [A])
    have T:HasDerivAt (fun x=>rad x a) (1 / |a|) 0:=by
      convert (J.const_add |a|).div_const 2 using 1
      · rfl
      · simp only [mul_zero,add_zero,Real.sqrt_sq_eq_abs]
        field_simp [A0.ne'] <;> norm_num
    have R:=T.pow 4
    apply HasDerivAt.hasDerivWithinAt
    convert R using 1
    simp [rad_zero]
    field_simp [A0.ne']
    nlinarith [sq_abs a]

def actualAtom(a x:ℝ):ℝ:=rad x a^4/d (sPath x) a

theorem actual_atom_zero(a:ℝ):actualAtom a 0=atom0 a:=by
  rw [actualAtom,rad_fourth_zero,sPath_zero,atom0]

theorem actual_d_jet(a:ℝ):
    HasDerivAt (fun x=>d (sPath x) a)
      ((4/3)*(2*(1/12)+(a-1/2)^2+(a+1/2)^2)) 0:=by
  have A:=sPath_jet.add_const ((a-1/2)^2)
  have B:=sPath_jet.add_const ((a+1/2)^2)
  convert A.mul B using 1
  · rfl
  · rw [sPath_zero]
    ring

theorem actual_atom_jet(a:ℝ):
    HasDerivWithinAt (actualAtom a) (atom1 a) (Ici 0) 0:=by
  have A:=rad_fourth_jet a
  have B:HasDerivWithinAt (fun x=>d (sPath x) a)
      ((4/3)*(2*(1/12)+(a-1/2)^2+(a+1/2)^2)) (Ici 0) 0:=(actual_d_jet a).hasDerivWithinAt
  have N:d (sPath 0) a≠0:=by rw [sPath_zero];unfold d;positivity
  have J:=A.div B N
  convert J using 1
  · rfl
  · rw [sPath_zero,rad_fourth_zero]
    unfold atom1
    have D:d (1/12) a≠0:=by unfold d;positivity
    field_simp [D] <;>ring

def transferSum(k:ℕ)(x:ℝ):ℝ:=∑j∈range k,actualAtom (aSite k j) x

theorem actual_sum_zero(k:ℕ):transferSum k 0=S0 k:=by unfold transferSum S0;simp_rw [actual_atom_zero]

theorem actual_sum_jet(k:ℕ):HasDerivWithinAt (transferSum k) (S1 k) (Ici 0) 0:=
  HasDerivWithinAt.fun_sum (fun j _=>actual_atom_jet (aSite k j))

def boundaryPath(k:ℕ)(x:ℝ):ℝ:=sPath x+(k:ℝ)^2/4
theorem boundaryPath_zero(k:ℕ):boundaryPath k 0=boundary k:=by unfold boundaryPath boundary den;rw [sPath_zero];ring

def boundarySum(k:ℕ)(x:ℝ):ℝ:=boundaryPath k x*transferSum k x

theorem boundarySum_zero(k:ℕ):boundarySum k 0=(k:ℝ)*((k:ℝ)^2-1)/4:=by
  unfold boundarySum;rw [boundaryPath_zero,actual_sum_zero,actual_boundary0]

theorem boundarySum_jet(k:ℕ):HasDerivWithinAt (boundarySum k) 0 (Ici 0) 0:=by
  have A:HasDerivWithinAt (boundaryPath k) (4/3) (Ici 0) 0:=
    (sPath_jet.add_const ((k:ℝ)^2/4)).hasDerivWithinAt
  have B:=actual_sum_jet k
  convert A.mul B using 1
  · rfl
  · rw [boundaryPath_zero,actual_sum_zero]
    rw [add_comm]
    exact (actual_boundary1 k).symm

#print axioms rad_fourth_jet
#print axioms actual_atom_jet
#print axioms boundarySum_jet
end AdS5CFT4.Perturbative.DefectTransfer
