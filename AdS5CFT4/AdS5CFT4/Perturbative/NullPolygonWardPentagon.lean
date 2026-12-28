import AdS5CFT4.Perturbative.NullPolygonWardUniqueness
/-! A genuine nondegenerate real 2→3 massless scattering pentagon,
not a fictitious affine-rank input. Incoming E=6 each along ±z,
outgoing energies 3,4,5 with transverse spatial momenta forming
a 3-4-5 triangle. All adjacent intervals are null, all independent
nonadjacent invariants nonzero, and the five cusps have full
affine rank. -/
noncomputable section
namespace AdS5CFT4.Perturbative.NullPolygonWard
open Finset AdS5CFT4.Moduli

def pentagon:Fin 5→Vec:=![![0,0,0,0],![-6,0,0,-6],![-12,0,0,0],![-9,3,0,0],![-5,3,4,0]]

theorem physicalPentagon_null(i:Fin 5):dist2 (pentagon i) (pentagon (i+1))=0:=by
  fin_cases i <;> norm_num [pentagon,dist2,minkowski4,Fin.sum_univ_four,Pi.sub_apply]

theorem physicalPentagon_nonzero(i:Fin 5):dist2 (pentagon i) (pentagon (i+2))≠0:=by
  fin_cases i <;> norm_num [pentagon,dist2,minkowski4,Fin.sum_univ_four,Pi.sub_apply]

theorem physicalPentagon_rank:AffineIndependent ℝ pentagon:=by
  apply (affineIndependent_iff_of_fintype _ pentagon).mpr
  intro w S W
  have E:(∑ i,w i • pentagon i)=0:=by
    rw [←Finset.weightedVSub_eq_linear_combination univ S]
    exact W
  have H(j:Fin 4):∑ i,w i*pentagon i j=0:=by
    have H:=congrArg (fun x:Vec=>x j) E
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using H
  simp only [Fin.sum_univ_five] at S H
  have H0:=H 0
  have H1:=H 1
  have H2:=H 2
  have H3:=H 3
  norm_num [pentagon] at H0 H1 H2 H3
  have E0:w 0=0:=by linarith only [S,H0,H1,H2,H3]
  have E1:w 1=0:=by linarith only [S,H0,H1,H2,H3]
  have E2:w 2=0:=by linarith only [S,H0,H1,H2,H3]
  have E3:w 3=0:=by linarith only [S,H0,H1,H2,H3]
  have E4:w 4=0:=by linarith only [S,H0,H1,H2,H3]
  intro i
  fin_cases i <;> assumption

theorem physicalPentagon_unique(c:Fin 5→ℝ)
    (D:∑i,c i=0)(K:∀b:Vec,∑i,c i*fiveWeight b pentagon i=0):∀i,c i=0:=
  five_homogeneous pentagon c physicalPentagon_rank D K

#print axioms physicalPentagon_null
#print axioms physicalPentagon_unique
end AdS5CFT4.Perturbative.NullPolygonWard
