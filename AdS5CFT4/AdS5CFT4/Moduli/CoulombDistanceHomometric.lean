import AdS5CFT4.Moduli.CoulombDistanceGram
/-! A concrete ambiguity of the UNLABELLED physical W mass
spectrum. Six marked branes on a line can yield equal unordered
mass multisets while their distance matrices are not even related
by a color permutation. The example is centered, hence also a
traceless SU(6) vacuum. -/
noncomputable section
namespace AdS5CFT4.Moduli.DistanceGeometry
open AdS5CFT4.Moduli.StaticForce
open Finset
open scoped BigOperators

def aLine:Fin 6→ℝ:=![0,1,4,10,12,17]
def bLine:Fin 6→ℝ:=![0,1,8,11,13,17]
def lineVac(p:Fin 6→ℝ):Positions 6:=
  fun a j=>if j=0 then p a-(∑ i,p i)/6 else 0

theorem line_traceless(p:Fin 6→ℝ)(j:Fin 6):∑a,lineVac p a j=0:=by
  by_cases h:j=0
  · simp only [lineVac,h,if_true,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    push_cast
    ring
  · simp [lineVac,h]

theorem physical_line_mass(p:Fin 6→ℝ)(a b:Fin 6):
    physicalMass 1 (lineVac p) a b=|p b-p a|:=by
  rw [norm_point_mass (by norm_num:0<(1:ℝ)),one_mul]
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [point,scalarCoordinates,lineVac,PiLp.sub_apply,Fin.sum_univ_succ,sq_abs]

def unorderedPairs:List (Fin 6×Fin 6):=[
  (0,1),(0,2),(0,3),(0,4),(0,5),
  (1,2),(1,3),(1,4),(1,5),
  (2,3),(2,4),(2,5),
  (3,4),(3,5),(4,5)]

theorem unorderedPairs_complete (p:Fin 6×Fin 6):p∈unorderedPairs ↔ p.1<p.2:=by
  rcases p with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;> decide

theorem unorderedPairs_unique:unorderedPairs.Nodup:=by decide

def massRead(p:Fin 6→ℝ):List ℝ:=
  unorderedPairs.map (fun ab=>physicalMass 1 (lineVac p) ab.1 ab.2)

def intListA:List ℕ:=[1,4,10,12,17,3,9,11,16,6,8,13,2,7,5]
def intListB:List ℕ:=[1,8,11,13,17,7,10,12,16,3,5,9,2,6,4]

theorem actual_a_mass:massRead aLine=intListA.map (fun n:ℕ=>(n:ℝ)):=by
  simp [massRead,unorderedPairs,intListA,physical_line_mass,aLine]
  norm_num

theorem actual_b_mass:massRead bLine=intListB.map (fun n:ℕ=>(n:ℝ)):=by
  simp [massRead,unorderedPairs,intListB,physical_line_mass,bLine]
  norm_num

theorem identical_unlabelled_masses:(massRead aLine).Perm (massRead bLine):=by
  rw [actual_a_mass,actual_b_mass]
  exact (show intListA.Perm intListB by decide).map _

def rowMass2(p:Fin 6→ℝ)(a:Fin 6):ℝ:=∑ b,(physicalMass 1 (lineVac p) a b)^2

theorem actual_a_row:rowMass2 aLine 5=788:=by
  simp [rowMass2,physical_line_mass,aLine,Fin.sum_univ_succ,sq_abs]
  norm_num

theorem actual_b_rows (a:Fin 6):rowMass2 bLine a≤678:=by
  fin_cases a <;> norm_num [rowMass2,physical_line_mass,bLine,Fin.sum_univ_succ,sq_abs]

theorem no_relabelled_distance_match:
    ¬∃ σ:Equiv.Perm (Fin 6),∀ a b,
      physicalMass 1 (lineVac aLine) a b=physicalMass 1 (lineVac bLine) (σ a) (σ b):=by
  rintro ⟨σ,h⟩
  have E:rowMass2 aLine 5=rowMass2 bLine (σ 5):=by
    unfold rowMass2
    simp_rw [h]
    exact Equiv.sum_comp σ (fun b:Fin 6=>(physicalMass 1 (lineVac bLine) (σ 5) b)^2)
  rw [actual_a_row] at E
  have H:=actual_b_rows (σ 5)
  linarith

#print axioms line_traceless
#print axioms identical_unlabelled_masses
#print axioms no_relabelled_distance_match
end AdS5CFT4.Moduli.DistanceGeometry
