import AdS5CFT4.Localization.WallAlternant
import AdS5CFT4.Localization.WallQuiverMeasure
import AdS5CFT4.Localization.WallPhysical
/-! # An entire T[SU(N)] gauge integration layer
The mixed Gram entries are actual two-hyper U(1) integrals. The
matrix determinant factors of FI and mass differences are accounted
for before the next integration, including coinciding mass points. -/
open Real MeasureTheory Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.WallAssembly
open WallHyper WallQuiver
def Gram {n:ℕ}(m e:E (n+1)):Matrix (Fin n) (Fin n) ℂ:=WallAndreief.G (f (tail e) (e 0) (m 0)) (g (tail m))
theorem gram {n:ℕ}(m e:E (n+1))(i j:Fin n):
    Gram m e i j=WallPhysical.Z₂ (m 0) (m j.succ) (e i.succ-e 0):=by
  unfold Gram WallAndreief.G f g WallPhysical.Z₂ tail;rw [Matrix.of_apply];apply integral_congr_ae;apply ae_of_all;intro x;push_cast;ring
theorem finite_gram {n:ℕ}(m e:E (n+1))(i j:Fin n):
    Integrable (fun x:ℝ ↦f (tail e) (e 0) (m 0) i x*g (tail m) j x):=by
  convert WallPhysical.L1 (m 0) (m j.succ) (e i.succ-e 0) using 1
  funext x;unfold f g tail;push_cast;ring
theorem integrated {n:ℕ}(m e:E (n+1))(t:E n→ℂ)
    (T:∀x,B (tail e)*(Δ x:ℂ)*t x=(A x (tail e)).det):
    B (tail e)*(Δ (tail m):ℂ)*(∫x:E n,WallQuiver.inner m (e 0) t x)=(n.factorial:ℂ)*(Gram m e).det:=by
  rw [←integral_const_mul]
  simp_rw [join m e t _ (T _)]
  exact WallAndreief.integral (finite_gram m e)
def minor {n:ℕ}(m e:E (n+1)):WallAlternant.M n:=Matrix.of fun i j ↦phase (e j.succ-e 0) (m i.succ)-phase (e j.succ-e 0) (m 0)
theorem bordered {n:ℕ}(m e:E (n+1)):
    (A m e).det=plane (e 0) m*(minor m e).det:=by
  rw [phase_factor m e (e 0)]
  congr 1
  exact WallAlternant.border _ (fun i ↦by simp [A,phase_zero])
theorem gram_det {n:ℕ}(m e:E (n+1))(E0:Function.Injective e):
    (minor m e).det=
      Complex.I^n*((∏i:Fin n,s (e i.succ-e 0):ℝ):ℂ)*((∏i:Fin n,s (m i.succ-m 0):ℝ):ℂ)*(Gram m e).det:=by
  have X(i j:Fin n):minor m e i j=(s (m i.succ-m 0):ℂ)*(Complex.I*(s (e j.succ-e 0):ℂ)*Gram m e j i):=by
    have P:e j.succ-e 0≠0:=sub_ne_zero.mpr (fun H ↦Fin.succ_ne_zero j (E0 H))
    have J:=WallPhysical.node (a:=m 0) (b:=m i.succ) P
    rw [←gram m e j i] at J
    rw [phase_comm (m 0),phase_comm (m i.succ)] at J
    change phase (e j.succ-e 0) (m i.succ)-phase (e j.succ-e 0) (m 0)=_
    have K:s (m 0-m i.succ)= -s (m i.succ-m 0):=by unfold s;rw [show m 0-m i.succ= -(m i.succ-m 0) by ring,mul_neg,sinh_neg];ring
    rw [K,Complex.ofReal_neg] at J;linear_combination J
  have D:minor m e=diagonal (fun i:Fin n ↦(s (m i.succ-m 0):ℂ))*(Gram m e).transpose*
      diagonal (fun j:Fin n ↦Complex.I*(s (e j.succ-e 0):ℂ)):=by
    ext i j;rw [mul_diagonal,diagonal_mul,transpose_apply,X];ring
  rw [D,det_mul,det_mul,det_diagonal,det_diagonal,det_transpose]
  simp [prod_mul_distrib,←Complex.ofReal_prod];ring
#print axioms integrated
#print axioms gram_det
end AdS5CFT4.Localization.WallAssembly
