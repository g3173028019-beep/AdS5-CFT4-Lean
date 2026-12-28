import AdS5CFT4.SUSY.HarmonicExactSiteCut
import AdS5CFT4.SUSY.HarmonicSiteCutCharges
import AdS5CFT4.SUSY.SingletonNumberBasis
/-! The finite degree budget for a fixed classical energy
and length is not an arbitrary UV truncation. An actual
singleton has Δ=1+(n_a+n_b)/2 and at most four fermionic
oscillators, so a homogeneous length L with 2Δ_total≤E
has total oscillator degree ≤E+2L. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical BigOperators

def soloOccupation (u:SiteOcc):Singleton.Occupation:=
  (Finsupp.equivFunOnFinite.symm u.1,univ.filter (fun q=>u.2 q))
def twiceDimension (u:SiteOcc):ℕ:=2+∑q,u.1 q

theorem actual_site_dimension (u:SiteOcc):(twiceDimension u:ℂ)=
    2*Singleton.dim (soloOccupation u).1 := by
  unfold twiceDimension Singleton.dim Singleton.na Singleton.nb
  simp [soloOccupation,Fintype.sum_sum_type,Nat.cast_sum]
  ring

lemma site_ferm_bound (u:SiteOcc):siteFermions u≤4:=by
  have H:=card_le_univ (univ.filter (fun q:Fin 4=>u.2 q))
  simpa [siteFermions] using H

theorem site_degree_bound (u:SiteOcc):siteDegree u≤twiceDimension u+2:=by
  have H:=site_ferm_bound u
  simp only [siteDegree,twiceDimension,siteFermions] at H ⊢
  omega

theorem total_degree_budget {l E:ℕ} (a:Fin l→SiteOcc)
    (H:(∑i,twiceDimension (a i))≤E): (∑i,siteDegree (a i))≤E+2*l := by
  calc
    _≤∑i:Fin l,(twiceDimension (a i)+2) := sum_le_sum (fun i _=>site_degree_bound (a i))
    _= (∑i,twiceDimension (a i))+2*l := by
      rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin]
      simp [nsmul_eq_mul,mul_comm]
    _≤_ := Nat.add_le_add_right H _

#print axioms actual_site_dimension
#print axioms total_degree_budget
end AdS5CFT4.SUSY.HarmonicPair
