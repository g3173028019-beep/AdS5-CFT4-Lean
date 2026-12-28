import AdS5CFT4.Moduli.LLMMultiFluxFields
import AdS5CFT4.Moduli.LLMMultiFluxDiskData
/-! Boundary values of the actual total LLM fields. Other bands
contribute zero color difference at a selected strict interface.
This is needed before computing RR potentials of the total field. -/
noncomputable section
namespace AdS5CFT4.Moduli.LLM.Flux.Multi
open Real Set Filter Finset
open scoped Topology BigOperators
variable {ι:Type*}[DecidableEq ι]

def colorDiff(B:Bands ι)(i:ι)(r:ℝ):ℝ:=color (B.b i) r-color (B.a i) r
def colorTotal(B:Bands ι)(r:ℝ):ℝ:=1/2+∑i∈B.I,colorDiff B i r
def boundary(B:Bands ι)(r:ℝ):Prop:=
  ∃i∈B.I,(r=B.a i ∧ 0<r) ∨ r=B.b i

theorem color_outside (B:Bands ι){i:ι}(hi:i∈B.I){r:ℝ}(r0:0≤r)
    (out:r<B.a i ∨ B.b i<r):colorDiff B i r=0:=by
  obtain ⟨a0,ab⟩:=B.positive i hi
  have b0:0<B.b i:=a0.trans_lt ab
  rcases out with h|h
  · have aP:0<B.a i:=r0.trans_lt h
    simp [colorDiff,color,aP.ne',b0.ne',h,h.trans ab]
  · have ar:=ab.trans h
    simp [colorDiff,color,b0.ne',not_lt.mpr h.le,h.ne',not_lt.mpr ar.le,ar.ne']

theorem color_inside (B:Bands ι){i:ι}(hi:i∈B.I){r:ℝ}(ar:B.a i<r)(rb:r<B.b i):
    colorDiff B i r= -1:=by
  obtain ⟨a0,ab⟩:=B.positive i hi
  have bp:0<B.b i:=a0.trans_lt ab
  norm_num [colorDiff,color,bp.ne',rb,not_lt.mpr ar.le,ar.ne']

theorem color_lower (B:Bands ι){i:ι}(hi:i∈B.I)(ap:0<B.a i):
    colorDiff B i (B.a i)= -(1/2):=by
  obtain ⟨_,ab⟩:=B.positive i hi
  simp [colorDiff,color,ap.ne',(ap.trans ab).ne',ab]

theorem color_upper (B:Bands ι){i:ι}(hi:i∈B.I):
    colorDiff B i (B.b i)= -(1/2):=by
  obtain ⟨a0,ab⟩:=B.positive i hi
  simp [colorDiff,color,(a0.trans_lt ab).ne',not_lt.mpr ab.le,ab.ne']

theorem outside_other (B:Bands ι){i j:ι}(hi:i∈B.I)(hj:j∈B.I)(ne:j≠i){r:ℝ}
    (ar:B.a i≤r)(rb:r≤B.b i):r<B.a j ∨ B.b j<r:=by
  rcases B.separate i hi j hj ne.symm with h|h
  · exact Or.inl (rb.trans_lt h)
  · exact Or.inr (h.trans_le ar)

theorem total_inside (B:Bands ι){i:ι}(hi:i∈B.I){r:ℝ}(ar:B.a i<r)(rb:r<B.b i):
    colorTotal B r= -(1/2):=by
  unfold colorTotal
  rw [sum_eq_single_of_mem i hi]
  · rw [color_inside B hi ar rb];norm_num
  · intro j hj ne
    exact color_outside B hj ((B.positive i hi).1.trans ar.le) (outside_other B hi hj ne ar.le rb.le)

theorem total_outside (B:Bands ι){r:ℝ}(r0:0≤r)
    (out:∀i∈B.I,r<B.a i ∨ B.b i<r):colorTotal B r=1/2:=by
  unfold colorTotal
  rw [sum_eq_zero (fun i hi=>color_outside B hi r0 (out i hi)),add_zero]

theorem total_boundary (B:Bands ι){r:ℝ}(edge:boundary B r):colorTotal B r=0:=by
  obtain ⟨i,hi,h⟩:=edge
  obtain ⟨a0,ab⟩:=B.positive i hi
  have ar:B.a i≤r:=by rcases h with ⟨e,_⟩|e <;>rw [e];exact ab.le
  have rb:r≤B.b i:=by rcases h with ⟨e,_⟩|e <;>rw [e];exact ab.le
  unfold colorTotal
  rw [sum_eq_single_of_mem i hi]
  · rcases h with ⟨e,p⟩|e
    · subst r;rw [color_lower B hi p];ring
    · subst r;rw [color_upper B hi];ring
  · intro j hj ne
    exact color_outside B hj (a0.trans ar) (outside_other B hi hj ne ar rb)

theorem Z_limit (B:Bands ι){r:ℝ}(r0:0≤r):
    Tendsto (Z B r) (𝓝[>] 0) (𝓝 (colorTotal B r)):=by
  unfold Z colorTotal colorDiff
  apply Tendsto.const_add
  apply tendsto_finsetSum
  intro i hi
  obtain ⟨a0,ab⟩:=B.positive i hi
  exact (disk_color (a0.trans ab.le) r0).sub (disk_color a0 r0)

theorem yV_limit (B:Bands ι){r:ℝ}(r0:0≤r):
    Tendsto (fun y=>y*V B r y) (𝓝[>] 0)
      (𝓝 (∑i∈B.I,((if r=B.b i then B.b i/2 else 0)-(if r=B.a i then B.a i/2 else 0)))):=by
  simp only [V,mul_sum,mul_sub]
  apply tendsto_finsetSum
  intro i hi
  obtain ⟨a0,ab⟩:=B.positive i hi
  exact (disk_V_edge (a0.trans ab.le) r0).sub (disk_V_edge a0 r0)

theorem boundary_positive (B:Bands ι){r:ℝ}(e:boundary B r):0<r:=by
  obtain ⟨i,hi,h⟩:=e
  rcases h with ⟨_,p⟩|e
  · exact p
  · rw [e];exact (B.positive i hi).1.trans_lt (B.positive i hi).2

#print axioms total_inside
#print axioms total_boundary
#print axioms Z_limit
#print axioms yV_limit
end AdS5CFT4.Moduli.LLM.Flux.Multi
