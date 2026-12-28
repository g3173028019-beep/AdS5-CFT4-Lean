import AdS5CFT4.Localization.DGWLattice
/-! Actual positively regular Schwinger kernel for the line-defect
automorphic lift of arXiv:2409.12786 Eq.4.4. Distinct from the ordinary
local DGW theta: the fixed primitive charge row removes its entire
parallel lattice and supplies a third Gaussian weight. -/
noncomputable section
open Real UpperHalfPlane Matrix EisensteinSeries
open scoped MatrixGroups UpperHalfPlane
namespace AdS5CFT4.Localization.DyonicSchwinger
open IIBR4Lattice DGWLattice

def charge(ρ:SL(2,ℤ)):Lattice:=fun j↦(ρ:Matrix (Fin 2) (Fin 2) ℤ) 1 j
def pairing(c v:Lattice):ℤ:=v 0*c 1-v 1*c 0

theorem charge_det(ρ:SL(2,ℤ)):
    (ρ:Matrix (Fin 2) (Fin 2) ℤ) 0 0*(charge ρ) 1-
      (ρ:Matrix (Fin 2) (Fin 2) ℤ) 0 1*(charge ρ) 0=1:=by
  have E:=ρ.property
  rw [Matrix.det_fin_two] at E
  exact E

theorem charge_nonzero(ρ:SL(2,ℤ)):charge ρ≠0:=by
  intro E
  have H:=charge_det ρ
  simp [E] at H

theorem parallel_iff(ρ:SL(2,ℤ))(v:Lattice):
    pairing (charge ρ) v=0↔∃k:ℤ,v=k•charge ρ:=by
  constructor
  · intro H
    let a:ℤ:=(ρ:Matrix (Fin 2) (Fin 2) ℤ) 0 0
    let b:ℤ:=(ρ:Matrix (Fin 2) (Fin 2) ℤ) 0 1
    refine ⟨a*v 1-b*v 0,?_⟩
    have E:=charge_det ρ
    change a*(charge ρ) 1-b*(charge ρ) 0=1 at E
    unfold pairing at H
    funext j
    fin_cases j
    · change v 0=(a*v 1-b*v 0)*(charge ρ) 0
      linear_combination -v 0*E+a*H
    · change v 1=(a*v 1-b*v 0)*(charge ρ) 1
      linear_combination -v 1*E+b*H
  · rintro ⟨k,rfl⟩
    unfold pairing
    simp only [Pi.smul_apply,zsmul_eq_mul]
    ring

theorem pairing_transport(A:SL(2,ℤ))(c v:Lattice):
    pairing (IIBR4Lattice.reindex A c) (IIBR4Lattice.reindex A v)=pairing c v:=by
  have E:=A.property
  rw [Matrix.det_fin_two] at E
  unfold pairing IIBR4Lattice.reindex
  dsimp
  simp only [Matrix.vecMul,dotProduct,Fin.sum_univ_two]
  linear_combination (v 0*c 1-v 1*c 0)*E

theorem charge_transport(ρ A:SL(2,ℤ)):charge (ρ*A)=IIBR4Lattice.reindex A (charge ρ):=by
  funext j
  unfold charge IIBR4Lattice.reindex
  rw [Matrix.SpecialLinearGroup.coe_mul]
  rfl

/-- In the original convention Im(ρ·τ)=π/cost(τ,charge ρ).
The term below is exactly Eq.4.4 with the thermal diagonal charge
line excluded. -/
def heat(ρ:SL(2,ℤ))(z:ℍ)(t1 t2 t3:ℝ)(v:Lattice):ℝ:=
  if pairing (charge ρ) v=0 then 0 else
    exp (-(t1/cost z (charge ρ))-t2*cost z v-
      t3*π^2*(pairing (charge ρ) v:ℝ)^2/cost z (charge ρ))

def theta(ρ:SL(2,ℤ))(z:ℍ)(t1 t2 t3:ℝ):ℝ:=∑'v,heat ρ z t1 t2 t3 v

theorem heat_transport(ρ A:SL(2,ℤ))(z:ℍ)(t1 t2 t3:ℝ)(v:Lattice):
    heat ρ (A•z) t1 t2 t3 v=heat (ρ*A) z t1 t2 t3 (IIBR4Lattice.reindex A v):=by
  unfold heat
  rw [charge_transport,pairing_transport,cov A z,cov A z]

theorem theta_covariance(ρ A:SL(2,ℤ))(z:ℍ)(t1 t2 t3:ℝ):
    theta ρ (A•z) t1 t2 t3=theta (ρ*A) z t1 t2 t3:=by
  unfold theta
  simp_rw [heat_transport ρ A z]
  exact (IIBR4Lattice.reindex A).tsum_eq _

#print axioms parallel_iff
#print axioms theta_covariance
end AdS5CFT4.Localization.DyonicSchwinger
