import AdS5CFT4.Localization.RectangleRankAlgebra
/-! Genuine punctured complex local limits for every color and every
rectangular grid. Only the supplied physical contour weighting and
regulated original-sector reduction are external. -/
noncomputable section
open Complex Finset Filter
open scoped Topology
namespace AdS5CFT4.Localization.RectangleRank
open InstantonRectangle

theorem rank_near{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(i:Fin N):
    ∀ᶠv:ℂ in 𝓝[≠] Complex.I,∀j:Fin N,∀k:ℤ,shift (shifted a i j v) k≠0:=by
  apply eventually_all.2
  intro j
  by_cases H:j=i
  · subst j
    filter_upwards [near_upper 1 (by norm_num)] with v V
    simpa [shifted] using V.1
  · have D:a i-a j≠0:=sub_ne_zero.mpr (A.ne (Ne.symm H))
    filter_upwards [near_upper (a i-a j) D] with v V
    exact V.2

theorem shifted_pole_nonzero{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(i j:Fin N)
    (H:j≠i)(p q:ℝ):
    shifted a i j Complex.I-Complex.I≠0 ∧
    shifted a i j Complex.I+Complex.I*((p:ℂ)+q-1)≠0:=by
  have D:a i-a j≠0:=sub_ne_zero.mpr (A.ne (Ne.symm H))
  have E:((a i-a j:ℝ):ℂ)≠0:=by exact_mod_cast D
  refine ⟨?_,?_⟩
  · rw [show shifted a i j Complex.I-Complex.I=((a i-a j:ℝ):ℂ) by unfold shifted;ring]
    exact E
  · intro E
    have C:=congrArg Complex.re E
    simp [shifted,Complex.mul_re] at C
    exact D C

theorem shifted_edge_CA{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(i j:Fin N)
    (H:j≠i)(p q:ℝ):ContinuousAt (fun v:ℂ↦edge p q (shifted a i j v)) Complex.I:=by
  obtain ⟨B,C⟩:=shifted_pole_nonzero a A i j H p q
  exact (edge_CA _ _ _ B C).comp (f:=shifted a i j) (x:=Complex.I)
    (show ContinuousAt (shifted a i j) Complex.I from (continuous_id.add continuous_const).continuousAt)

theorem shifted_simple_CA{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(i j:Fin N)
    (H:j≠i)(p q:ℝ):ContinuousAt (fun v:ℂ↦simple p q (shifted a i j v)) Complex.I:=by
  obtain ⟨B,C⟩:=shifted_pole_nonzero a A i j H p q
  exact (simple_CA _ _ _ B C).comp (f:=shifted a i j) (x:=Complex.I)
    (show ContinuousAt (shifted a i j) Complex.I from (continuous_id.add continuous_const).continuousAt)

theorem edgeProd_CA{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(i:Fin N)(T:Finset (Fin N))
    (H:∀j∈T,j≠i)(p q:ℝ):ContinuousAt (edgeProd p q a i T) Complex.I:=by
  unfold ContinuousAt edgeProd
  exact tendsto_finsetProd T (fun j J↦(shifted_edge_CA a A i j (H j J) p q).tendsto)

theorem correction_CA{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(i:Fin N)(T:Finset (Fin N))
    (H:∀j∈T,j≠i)(p q:ℝ):ContinuousAt (correctionSum p q a i T) Complex.I:=by
  unfold ContinuousAt correctionSum
  exact tendsto_finsetSum T (fun j J↦((shifted_simple_CA a A i j (H j J) p q).mul
    (edgeProd_CA a A i (T.erase j) (fun l L↦H l (mem_of_mem_erase L)) p q)).tendsto)

theorem removed_rank_CA{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(i:Fin N)(p q:ℝ)
    (P:0<p)(Q:0<q):ContinuousAt (removedRank p q a i) Complex.I:=by
  have B:Complex.I+Complex.I*((p:ℂ)+q-1)≠0:=by
    rw [show Complex.I+Complex.I*((p:ℂ)+q-1)=Complex.I*((p:ℂ)+q) by ring]
    exact mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (add_pos P Q).ne')
  have E:=edgeProd_CA a A i (univ.erase i) (fun j J↦(mem_erase.mp J).1) p q
  have F:=correction_CA a A i (univ.erase i) (fun j J↦(mem_erase.mp J).1) p q
  have R:=removed_CA p q Complex.I B
  have S:=simpleRemoved_CA p q Complex.I B
  unfold removedRank
  exact ((R.const_mul _).mul E).add (((S.mul E).add (R.mul F)).const_mul _)

theorem actual_grid_pole{N:ℕ}(a:Fin N→ℝ)(A:Function.Injective a)(i:Fin N)(p q:ℕ)
    (P:0<p)(Q:0<q):
    Tendsto (fun v:ℂ↦(v-Complex.I)*grid p q a i v) (𝓝[≠] Complex.I)
      (𝓝 (removedRank p q a i Complex.I)):=by
  have B:0<(p:ℝ):=by exact_mod_cast P
  have C:0<(q:ℝ):=by exact_mod_cast Q
  have H:ContinuousAt (removedRank p q a i) Complex.I:=by exact_mod_cast removed_rank_CA a A i p q B C
  apply (H.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [rank_near a A i,self_mem_nhdsWithin] with v V J
  rw [actual_color_grid p q a i v V,actual_rank_cancel _ _ _ _ _ J]

#print axioms actual_grid_pole
end AdS5CFT4.Localization.RectangleRank
