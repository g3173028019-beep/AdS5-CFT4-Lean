import AdS5CFT4.Perturbative.AdjointBoxColor

/-! # Faithful four-external-color trace coefficients at N≥4

Four distinct matrix indices lie in the physical complexified traceless
slice. The directed four-cycle detects just one oriented trace plus its
reverse. Two disjoint directed two-cycles detect just one double trace.
These six witness evaluations avoid assuming large-N trace independence,
and are not asserted for ranks below four.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.AdjointBox
open Matrix
variable {N : ℕ}

def tracePacket (x : Fin 3 → ℂ) (y : Fin 3 → ℂ) (A B C D : M N) : ℂ :=
  x 0 * single A B C D + x 1 * single A C B D + x 2 * single A B D C +
  y 0 * (A*B).trace * (C*D).trace + y 1 * (A*C).trace * (B*D).trace +
  y 2 * (A*D).trace * (B*C).trace

def E (i j : Fin N) : M N := Matrix.single i j 1

theorem trace_E {i j : Fin N} (h : i ≠ j) : (E i j).trace=0 := by
  simp [E,h]

theorem witness_cycle (x y : Fin 3 → ℂ) (i j k l : Fin N)
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) :
    tracePacket x y (E i j) (E j k) (E k l) (E l i)=x 0 ∧
    tracePacket x y (E i j) (E k l) (E j k) (E l i)=x 1 ∧
    tracePacket x y (E i j) (E j k) (E l i) (E k l)=x 2 := by
  simp [tracePacket,single,E,ij,ij.symm,ik,ik.symm,il,il.symm,
    jk,jk.symm,jl,jl.symm,kl,kl.symm]

theorem witness_pairs (x y : Fin 3 → ℂ) (i j k l : Fin N)
    (ij : i≠j) (ik : i≠k) (il : i≠l) (jk : j≠k) (jl : j≠l) (kl : k≠l) :
    tracePacket x y (E i j) (E j i) (E k l) (E l k)=y 0 ∧
    tracePacket x y (E i j) (E k l) (E j i) (E l k)=y 1 ∧
    tracePacket x y (E i j) (E k l) (E l k) (E j i)=y 2 := by
  simp [tracePacket,single,E,ij,ij.symm,ik,ik.symm,il,il.symm,
    jk,jk.symm,jl,jl.symm,kl,kl.symm]

theorem packet_faithful (hN : 4≤N) (x y : Fin 3 → ℂ)
    (h : ∀ A B C D : M N, A.trace=0 → B.trace=0 → C.trace=0 → D.trace=0 →
      tracePacket x y A B C D=0) : x=0 ∧ y=0 := by
  let i : Fin N := ⟨0,by omega⟩
  let j : Fin N := ⟨1,by omega⟩
  let k : Fin N := ⟨2,by omega⟩
  let l : Fin N := ⟨3,by omega⟩
  have ij : i≠j := by intro q; have v:=congrArg Fin.val q; norm_num [i,j,k,l] at v
  have ik : i≠k := by intro q; have v:=congrArg Fin.val q; norm_num [i,j,k,l] at v
  have il : i≠l := by intro q; have v:=congrArg Fin.val q; norm_num [i,j,k,l] at v
  have jk : j≠k := by intro q; have v:=congrArg Fin.val q; norm_num [i,j,k,l] at v
  have jl : j≠l := by intro q; have v:=congrArg Fin.val q; norm_num [i,j,k,l] at v
  have kl : k≠l := by intro q; have v:=congrArg Fin.val q; norm_num [i,j,k,l] at v
  obtain ⟨a,b,c⟩ := witness_cycle x y i j k l ij ik il jk jl kl
  obtain ⟨d,e,f⟩ := witness_pairs x y i j k l ij ik il jk jl kl
  rw [h _ _ _ _ (trace_E ij) (trace_E jk) (trace_E kl) (trace_E il.symm)] at a
  rw [h _ _ _ _ (trace_E ij) (trace_E kl) (trace_E jk) (trace_E il.symm)] at b
  rw [h _ _ _ _ (trace_E ij) (trace_E jk) (trace_E il.symm) (trace_E kl)] at c
  rw [h _ _ _ _ (trace_E ij) (trace_E ij.symm) (trace_E kl) (trace_E kl.symm)] at d
  rw [h _ _ _ _ (trace_E ij) (trace_E kl) (trace_E ij.symm) (trace_E kl.symm)] at e
  rw [h _ _ _ _ (trace_E ij) (trace_E kl) (trace_E kl.symm) (trace_E ij.symm)] at f
  constructor <;> funext t <;> fin_cases t <;> simp_all

#print axioms packet_faithful
end AdS5CFT4.Perturbative.AdjointBox
