import AdS5CFT4.Localization.IndexHaarCenterSubtracted
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.Pi

/-! The actual compact torus quotient which removes the common
center phase. The finite-degree angle map is a surjective continuous
group homomorphism, hence pushes normalized Haar probability to the
original torus Haar probability. No Jacobian or covering degree
normalization is assumed. -/
namespace AdS5CFT4.Localization.IndexHaarStable.CenterTorus
open MeasureTheory Finset Filter
open scoped Topology
noncomputable section

abbrev C:=UnitAddCircle
abbrev Torus (n:ℕ):=Fin n→C

local instance circleProb:IsProbabilityMeasure (volume:Measure C):=⟨UnitAddCircle.measure_univ⟩
local instance circleHaar:(volume:Measure C).IsAddHaarMeasure:=by
  change (volume:Measure (AddCircle (1:ℝ))).IsAddHaarMeasure
  infer_instance
local instance torusHaar(n:ℕ):(volume:Measure (Torus n)).IsAddHaarMeasure:=by
  change (Measure.pi (fun _:Fin n=>(volume:Measure C))).IsAddHaarMeasure
  exact Measure.pi.isAddHaarMeasure _

def special {n:ℕ}(s:Torus n):Torus (n+1):=Fin.snoc s (-∑i,s i)
def translate {n:ℕ}(s:Torus n)(θ:C):Torus n:=fun i=>s i+θ
def cover {n:ℕ}(v:Torus n×C):Torus (n+1):=translate (special v.1) v.2

theorem special_add {n:ℕ}(s t:Torus n):special (s+t)=special s+special t:=by
  funext i
  induction i using Fin.lastCases with
  | last=>simp [special,Fin.snoc_last,Pi.add_apply,sum_add_distrib,add_comm]
  | cast j=>simp [special,Fin.snoc_castSucc,Pi.add_apply]

def coverHom(n:ℕ):Torus n×C→+Torus (n+1) where
  toFun:=cover
  map_zero':=by
    funext i
    induction i using Fin.lastCases <;> simp [cover,translate,special]
  map_add':=by
    intro x y
    funext i
    simp only [cover,translate,Prod.fst_add,Prod.snd_add,special_add,Pi.add_apply]
    abel

theorem special_cont(n:ℕ):Continuous (special (n:=n)):=by
  apply continuous_pi
  intro i
  induction i using Fin.lastCases with
  | last=>simp only [special,Fin.snoc_last];fun_prop
  | cast j=>simp only [special,Fin.snoc_castSucc];fun_prop

theorem cover_cont(n:ℕ):Continuous (coverHom n):=by
  change Continuous (cover (n:=n))
  unfold cover translate
  have H:=special_cont n
  apply continuous_pi;intro i
  exact ((continuous_apply i).comp (H.comp continuous_fst)).add continuous_snd

theorem circle_divides(x:C)(n:ℕ)(N:0<n):∃θ:C,n•θ=x:=by
  obtain ⟨r,hr⟩:=QuotientAddGroup.mk_surjective x
  refine ⟨((r/(n:ℝ):ℝ):C),?_⟩
  rw [←AddCircle.coe_nsmul,nsmul_eq_mul]
  have J:(n:ℝ)≠0:=by exact_mod_cast N.ne'
  rw [mul_div_cancel₀ _ J,hr]

theorem cover_surjective(n:ℕ):Function.Surjective (coverHom n):=by
  intro x
  obtain ⟨θ,Hθ⟩:=circle_divides (∑i,x i) (n+1) (by omega)
  let s:Torus n:=fun i=>x i.castSucc-θ
  refine ⟨(s,θ),?_⟩
  change cover (s,θ)=x
  funext i
  induction i using Fin.lastCases with
  | cast j=>simp [cover,translate,special,s]
  | last=>
    have E:(n+1)•θ=(∑i:Fin n,x i.castSucc)+x (Fin.last n):=by
      simpa only [Fin.sum_univ_castSucc] using Hθ
    simp only [cover,translate,special,Fin.snoc_last,s,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,neg_sub]
    rw [succ_nsmul] at E
    abel_nf at E ⊢
    exact (add_left_cancel (a:=∑i:Fin n,x i.castSucc) (by simpa [add_assoc,add_comm,add_left_comm] using E.symm)).symm

theorem cover_preserves(n:ℕ):
    MeasurePreserving (coverHom n) (volume:Measure (Torus n×C)) (volume:Measure (Torus (n+1))):=by
  have M:Measurable (coverHom n):=(cover_cont n).measurable
  letI : IsProbabilityMeasure ((volume:Measure (Torus n×C)).map (coverHom n)):=
    (Measure.isProbabilityMeasure_map_iff M.aemeasurable).2 inferInstance
  letI : (volume:Measure (Torus n×C)).IsAddHaarMeasure:=by
    change ((volume:Measure (Torus n)).prod (volume:Measure C)).IsAddHaarMeasure
    exact Measure.prod.instIsAddHaarMeasure _ _
  letI : (Measure.map (coverHom n) (volume:Measure (Torus n×C))).IsAddHaarMeasure:=
    Measure.isAddHaarMeasure_map_of_isFiniteMeasure _ _ (cover_cont n) (cover_surjective n)
  exact ⟨M,Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _⟩

theorem center_invariant_integral(n:ℕ)(f:Torus (n+1)→ℝ)(F:Measurable f)
    (I:∀x θ,f (translate x θ)=f x):
    (∫x:Torus (n+1),f x) = ∫s:Torus n,f (special s):=by
  rw [←(cover_preserves n).map_eq,integral_map (cover_cont n).measurable.aemeasurable F.aestronglyMeasurable]
  change (∫v:Torus n×C,f (translate (special v.1) v.2))=_
  simp_rw [I]
  have E:(fun v:Torus n×C=>f (special v.1))=(fun v=>f (special v.1)*((1:ℝ):ℝ)):=by funext v;rw [mul_one]
  rw [E]
  change (∫v:Torus n×C,f (special v.1)*((1:ℝ):ℝ) ∂(volume:Measure (Torus n)).prod (volume:Measure C))=_
  rw [integral_prod_mul (fun s:Torus n=>f (special s)) (fun _:C=>(1:ℝ))]
  simp [UnitAddCircle.measure_univ]

#print axioms cover_surjective
#print axioms cover_preserves
#print axioms center_invariant_integral
end
end AdS5CFT4.Localization.IndexHaarStable.CenterTorus
