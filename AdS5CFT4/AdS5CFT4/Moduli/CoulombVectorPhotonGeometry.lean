import AdS5CFT4.Moduli.CoulombComptonThomson
/-! Literal massive spin-one charged root in the same broken SU2
compact connection and constant Cartan separation, rather than the
previous physical orthogonal scalar. Off-diagonal vector fields
are independent smooth four-component fields before imposing a
physical Proca condition. -/
noncomputable section
namespace AdS5CFT4.Moduli.ScalarPhoton
open Gauge Matrix LandauW Complex Finset
open scoped Matrix BigOperators

def vectorConnection(e:ℝ)(A W:Space→Smooth):Connection 2 Smooth:=
    fun μ=>photon e A μ+offRoot (W μ)
def vectorScalar(M:ℝ):ScalarLabel→Colour 2 Smooth:=
    fun i=>if i=0 then vacuum M else 0
def crossColor(z w:Smooth):Smooth:=w*star z-z*star w
def chargedCurl(e:ℝ)(A W:Space→Smooth)(μ ν:Space):Smooth:=
    chargedD e A μ (W ν)-chargedD e A ν (W μ)

theorem diagonal_add(z w:Smooth):diagonalRoot (z+w)=diagonalRoot z+diagonalRoot w:=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>simp [diagonalRoot] <;>ring

theorem off_neg(z:Smooth):offRoot (-z)= -offRoot z:=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>simp [offRoot]

theorem off_sub(z w:Smooth):offRoot (z-w)=offRoot z-offRoot w:=by
  rw [sub_eq_add_neg,off_add,off_neg,←sub_eq_add_neg]

theorem off_comm(z w:Smooth):
    bracket (offRoot z) (offRoot w)=diagonalRoot (crossColor z w):=by
  apply Matrix.ext;intro i j;fin_cases i <;>fin_cases j <;>
    simp [bracket,crossColor,offRoot,diagonalRoot] <;>ring

theorem diag_off_trace(z w:Smooth):pair (diagonalRoot z) (offRoot w)=0:=by
  simp [pair,diagonalRoot,offRoot,Matrix.trace,Fin.sum_univ_two]

theorem pair_total(z w:Smooth):
    pair (diagonalRoot z+offRoot w) (diagonalRoot z+offRoot w)=2*z^2-2*w*star w:=by
  have E:pair (diagonalRoot z+offRoot w) (diagonalRoot z+offRoot w)=
      pair (diagonalRoot z) (diagonalRoot z)+pair (diagonalRoot z) (offRoot w)+
        pair (offRoot w) (diagonalRoot z)+pair (offRoot w) (offRoot w):=by
    unfold pair
    rw [add_mul,mul_add,mul_add]
    simp [Matrix.trace_add]
    ring
  rw [E,actual_diagonal_pair,diag_off_trace,pair_symm (offRoot w) (diagonalRoot z),diag_off_trace,actual_off_pair]
  ring

theorem actual_vector_connection_compact(e:ℝ)(A W:Space→Smooth)(hA:∀μ,star (A μ)=A μ)(μ:Space):
    (vectorConnection e A W μ)ᴴ= -vectorConnection e A W μ:=by
  unfold vectorConnection
  rw [Matrix.conjTranspose_add,physical_photon_compact e A hA,actual_compact_off,neg_add]

theorem actual_vector_curvature(e:ℝ)(A W:Space→Smooth)(hA:∀μ,star (A μ)=A μ)(μ ν:Space):
    curv continuum (vectorConnection e A W) μ ν=
      diagonalRoot (halfCharge e*photonF A μ ν+crossColor (W μ) (W ν))+
      offRoot (chargedCurl e A W μ ν):=by
  have E:bracket (photon e A μ+offRoot (W μ)) (photon e A ν+offRoot (W ν))=
      bracket (photon e A μ) (photon e A ν)+bracket (photon e A μ) (offRoot (W ν))+
        bracket (offRoot (W μ)) (photon e A ν)+bracket (offRoot (W μ)) (offRoot (W ν)):=by
    unfold bracket
    noncomm_ring
  have S:bracket (offRoot (W μ)) (photon e A ν)= -bracket (photon e A ν) (offRoot (W μ)):=by
    unfold bracket;abel
  have H:curv continuum (vectorConnection e A W) μ ν=
      curv continuum (photon e A) μ ν+bracket (offRoot (W μ)) (offRoot (W ν))+
      (cov continuum (photon e A) μ (offRoot (W ν))-cov continuum (photon e A) ν (offRoot (W μ))) :=by
    unfold vectorConnection curv
    simp only [map_add,E,S,cov]
    abel
  rw [H,actual_cartan_F,off_comm,←diagonal_add,actual_cov_charged e A hA,actual_cov_charged e A hA,
    ←off_sub,chargedCurl]

theorem actual_vector_curvature_pair(e:ℝ)(A W:Space→Smooth)(hA:∀μ,star (A μ)=A μ)(μ ν:Space):
    pair (curv continuum (vectorConnection e A W) μ ν)
      (curv continuum (vectorConnection e A W) μ ν)=
      2*(halfCharge e*photonF A μ ν+crossColor (W μ) (W ν))^2-
      2*chargedCurl e A W μ ν*star (chargedCurl e A W μ ν):=by
  rw [actual_vector_curvature e A W hA,pair_total]

theorem actual_vector_mass(e M:ℝ)(A W:Space→Smooth)(μ:Space):
    cov continuum (vectorConnection e A W) μ (vacuum M)= -offRoot (fullCharge M*W μ):=by
  have E:bracket (photon e A μ+offRoot (W μ)) (vacuum M)=
      bracket (photon e A μ) (vacuum M)+bracket (offRoot (W μ)) (vacuum M):=by
    unfold bracket;noncomm_ring
  have S:bracket (offRoot (W μ)) (vacuum M)= -bracket (vacuum M) (offRoot (W μ)):=by unfold bracket;abel
  unfold cov vectorConnection
  rw [E,S,actual_w_mass_bracket]
  have V:=actual_cov_vac e M A μ
  unfold cov at V
  rw [←add_assoc,V,zero_add]

#print axioms actual_vector_connection_compact
#print axioms actual_vector_curvature
#print axioms actual_vector_mass
end AdS5CFT4.Moduli.ScalarPhoton
