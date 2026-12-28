import AdS5CFT4.Perturbative.QuarticAdjointTrace

/-! # Symmetric four-trace ribbon tensors on actual matrix units

The full color tensor has three conjugacy classes of permutation
networks. A cycle corresponds to a trace of the original units; each
insertion produces one matrix-unit delta, not an independent label
count. The class of a four-cycle, of a three-cycle plus fixed point, and
of two transpositions contains six, eight, and three elements.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.QuarticAdjoint
open Matrix Finset AdjointBox
open scoped BigOperators
variable {N : ℕ}

abbrev Slot := Fin 4
abbrev Color (N : ℕ) := Slot → Fin N
def p4 : Fin 6 → Slot → Slot :=
  ![![1,2,3,0],
    ![1,3,0,2],
    ![2,0,3,1],
    ![2,3,1,0],
    ![3,0,1,2],
    ![3,2,0,1]]
def p31 : Fin 8 → Slot → Slot :=
  ![![0,2,3,1],
    ![0,3,1,2],
    ![1,2,0,3],
    ![1,3,2,0],
    ![2,0,1,3],
    ![2,1,3,0],
    ![3,0,2,1],
    ![3,1,0,2]]
def p22 : Fin 3 → Slot → Slot :=
  ![![1,0,3,2],
    ![2,3,0,1],
    ![3,2,1,0]]

def network (p : Slot → Slot) (i j : Color N) : ℂ :=
  ∏ a,delta (j a) (i (p a))

def colorD (i j : Color N) : ℂ := D N (fun a=>unit (i a) (j a))

theorem unit_trace_two (i j k l : Fin N) :
    (unit i j * unit k l).trace=delta j k*delta l i := by
  rw [unit_mul,Matrix.trace_smul,unit_trace,smul_eq_mul,delta_comm i l]

theorem unit_trace_three (i j k l m n : Fin N) :
    (unit i j * unit k l * unit m n).trace=delta j k*delta l m*delta n i := by
  rw [unit_mul,Matrix.smul_mul,unit_mul,Matrix.trace_smul,Matrix.trace_smul,unit_trace]
  rw [delta_comm i n]
  simp [smul_eq_mul,mul_assoc]

theorem unit_trace_four (i j k l m n a b : Fin N) :
    (unit i j * unit k l * unit m n * unit a b).trace=
      delta j k*delta l m*delta n a*delta b i := by
  rw [unit_mul,Matrix.smul_mul,unit_mul,Matrix.smul_mul,Matrix.smul_mul,
    unit_mul,Matrix.trace_smul,Matrix.trace_smul,Matrix.trace_smul,unit_trace]
  rw [delta_comm i b]
  simp [smul_eq_mul,mul_assoc]

theorem p4_expand (i j : Color N) :
    (∑ a,network (p4 a) i j) =
      delta (j 0) (i 1) * delta (j 1) (i 2) * delta (j 2) (i 3) * delta (j 3) (i 0) +
      delta (j 0) (i 1) * delta (j 1) (i 3) * delta (j 2) (i 0) * delta (j 3) (i 2) +
      delta (j 0) (i 2) * delta (j 1) (i 0) * delta (j 2) (i 3) * delta (j 3) (i 1) +
      delta (j 0) (i 2) * delta (j 1) (i 3) * delta (j 2) (i 1) * delta (j 3) (i 0) +
      delta (j 0) (i 3) * delta (j 1) (i 0) * delta (j 2) (i 1) * delta (j 3) (i 2) +
      delta (j 0) (i 3) * delta (j 1) (i 2) * delta (j 2) (i 0) * delta (j 3) (i 1) := by
  simp only [network,p4,Fin.sum_univ_succ,Fin.prod_univ_succ,Finset.sum_empty,Finset.prod_empty,
    Finset.univ_eq_empty,mul_one,add_zero]
  change delta (j 0) (i 1) * (delta (j 1) (i 2) * (delta (j 2) (i 3) * (delta (j 3) (i 0)))) + (delta (j 0) (i 1) * (delta (j 1) (i 3) * (delta (j 2) (i 0) * (delta (j 3) (i 2)))) + (delta (j 0) (i 2) * (delta (j 1) (i 0) * (delta (j 2) (i 3) * (delta (j 3) (i 1)))) + (delta (j 0) (i 2) * (delta (j 1) (i 3) * (delta (j 2) (i 1) * (delta (j 3) (i 0)))) + (delta (j 0) (i 3) * (delta (j 1) (i 0) * (delta (j 2) (i 1) * (delta (j 3) (i 2)))) + (delta (j 0) (i 3) * (delta (j 1) (i 2) * (delta (j 2) (i 0) * (delta (j 3) (i 1))))))))) = _
  ring

theorem p31_expand (i j : Color N) :
    (∑ a,network (p31 a) i j) =
      delta (j 0) (i 0) * delta (j 1) (i 2) * delta (j 2) (i 3) * delta (j 3) (i 1) +
      delta (j 0) (i 0) * delta (j 1) (i 3) * delta (j 2) (i 1) * delta (j 3) (i 2) +
      delta (j 0) (i 1) * delta (j 1) (i 2) * delta (j 2) (i 0) * delta (j 3) (i 3) +
      delta (j 0) (i 1) * delta (j 1) (i 3) * delta (j 2) (i 2) * delta (j 3) (i 0) +
      delta (j 0) (i 2) * delta (j 1) (i 0) * delta (j 2) (i 1) * delta (j 3) (i 3) +
      delta (j 0) (i 2) * delta (j 1) (i 1) * delta (j 2) (i 3) * delta (j 3) (i 0) +
      delta (j 0) (i 3) * delta (j 1) (i 0) * delta (j 2) (i 2) * delta (j 3) (i 1) +
      delta (j 0) (i 3) * delta (j 1) (i 1) * delta (j 2) (i 0) * delta (j 3) (i 2) := by
  simp only [network,p31,Fin.sum_univ_succ,Fin.prod_univ_succ,Finset.sum_empty,Finset.prod_empty,
    Finset.univ_eq_empty,mul_one,add_zero]
  change delta (j 0) (i 0) * (delta (j 1) (i 2) * (delta (j 2) (i 3) * (delta (j 3) (i 1)))) + (delta (j 0) (i 0) * (delta (j 1) (i 3) * (delta (j 2) (i 1) * (delta (j 3) (i 2)))) + (delta (j 0) (i 1) * (delta (j 1) (i 2) * (delta (j 2) (i 0) * (delta (j 3) (i 3)))) + (delta (j 0) (i 1) * (delta (j 1) (i 3) * (delta (j 2) (i 2) * (delta (j 3) (i 0)))) + (delta (j 0) (i 2) * (delta (j 1) (i 0) * (delta (j 2) (i 1) * (delta (j 3) (i 3)))) + (delta (j 0) (i 2) * (delta (j 1) (i 1) * (delta (j 2) (i 3) * (delta (j 3) (i 0)))) + (delta (j 0) (i 3) * (delta (j 1) (i 0) * (delta (j 2) (i 2) * (delta (j 3) (i 1)))) + (delta (j 0) (i 3) * (delta (j 1) (i 1) * (delta (j 2) (i 0) * (delta (j 3) (i 2))))))))))) = _
  ring

theorem p22_expand (i j : Color N) :
    (∑ a,network (p22 a) i j) =
      delta (j 0) (i 1) * delta (j 1) (i 0) * delta (j 2) (i 3) * delta (j 3) (i 2) +
      delta (j 0) (i 2) * delta (j 1) (i 3) * delta (j 2) (i 0) * delta (j 3) (i 1) +
      delta (j 0) (i 3) * delta (j 1) (i 2) * delta (j 2) (i 1) * delta (j 3) (i 0) := by
  simp only [network,p22,Fin.sum_univ_succ,Fin.prod_univ_succ,Finset.sum_empty,Finset.prod_empty,
    Finset.univ_eq_empty,mul_one,add_zero]
  change delta (j 0) (i 1) * (delta (j 1) (i 0) * (delta (j 2) (i 3) * (delta (j 3) (i 2)))) + (delta (j 0) (i 2) * (delta (j 1) (i 3) * (delta (j 2) (i 0) * (delta (j 3) (i 1)))) + (delta (j 0) (i 3) * (delta (j 1) (i 2) * (delta (j 2) (i 1) * (delta (j 3) (i 0)))))) = _
  ring

theorem colorD_network (i j : Color N) :
    colorD i j=(N:ℂ)/3*(∑ a,network (p4 a) i j)-
      (∑ a,network (p31 a) i j)+2*(∑ a,network (p22 a) i j) := by
  rw [p4_expand,p31_expand,p22_expand]
  simp only [colorD,D_actual,symLoop,loop,insertion,sub_mul,mul_sub,Matrix.trace_sub,
    lr_mul,Matrix.mul_one,Matrix.one_mul,lr_trace,Matrix.trace_one,Fintype.card_fin,
    ←Matrix.mul_assoc,unit_trace_two,unit_trace_three,unit_trace_four,unit_trace]
  -- Align the trace of one unit with the outgoing-index delta convention.
  simp only [delta_comm (i 0) (j 0),delta_comm (i 1) (j 1),delta_comm (i 2) (j 2),
    delta_comm (i 3) (j 3)]
  ring

#print axioms colorD_network
end AdS5CFT4.Perturbative.QuarticAdjoint
