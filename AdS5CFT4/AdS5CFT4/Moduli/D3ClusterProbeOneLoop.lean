import AdS5CFT4.Moduli.D3ClusterProbeGeometry
import AdS5CFT4.Moduli.D3ProbeRootMatch

/-! Arbitrary unequal nonzero Coulomb masses seen by the real charged
probe roots. A one-loop proper-time determinant is a sum over the
actual charge-one complex root directions; the conjugate copy is not
counted twice. The same original heat-kernel and spin-supertrace are
used for every mass, with a rigorous finite-sum limit. This proves a
constant magnetic field low-order dictionary, not arbitrary-momentum
higher derivative vertices or higher-loop nonrenormalization. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi
open Filter Set Finset Matrix
open scoped Topology BigOperators
open Probe4 Schwinger

def splitStack {K:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))
    (v:Fin K→RealSix)(p:RealSix):Positions (rankTotal m+1):=
    Fin.cases p (fun a=>v (e.symm a).1)

def weakSplit {K:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))
    (v:Fin K→RealSix)(p:RealSix)(B:ℝ):ℝ:=
    ∑a:Fin (rankTotal m),singleRoot
      (Real.sqrt (massSq (displacement (splitStack m e v p) 0 a.succ))) B

theorem original_split_probe_mass {K:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))
    (v:Fin K→RealSix)(p:RealSix)(i:Fin K)(a:Fin (m i)):
    Real.sqrt (massSq (displacement (splitStack m e v p) 0 (e ⟨i,a⟩).succ))=rootM p (v i):=by
  unfold rootM
  congr 2
  funext I
  change splitStack m e v p 0 I-splitStack m e v p (e ⟨i,a⟩).succ I=p I-v i I
  simp [splitStack]

theorem actual_charged_split_root_count {K:ℕ}(m:Fin K→ℕ):
    Module.finrank ℂ (LinearMap.range (rows (rankTotal m)))=∑i,m i:=charged_rank (rankTotal m)

theorem weakSplit_sum {K:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))
    (v:Fin K→RealSix)(p:RealSix)(B:ℝ):
    weakSplit m e v p B=∑i:Fin K,(m i:ℝ)*singleRoot (rootM p (v i)) B:=by
  unfold weakSplit
  rw [←e.sum_comp (fun a=>singleRoot
    (Real.sqrt (massSq (displacement (splitStack m e v p) 0 a.succ))) B)]
  rw [Fintype.sum_sigma]
  simp_rw [original_split_probe_mass]
  simp

private theorem finite_limit {ι:Type*}(S:Finset ι)(f:ι→ℝ→ℝ)(g:ι→ℝ)
    (H:∀i∈S,Tendsto (f i) (𝓝[≠](0:ℝ)) (𝓝 (g i))):
    Tendsto (fun t:ℝ=>∑i∈S,f i t) (𝓝[≠]0) (𝓝 (∑i∈S,g i)):=by
  classical
  induction S using Finset.induction_on with
  | empty=>simp only [sum_empty];exact tendsto_const_nhds
  | @insert a s h ih=>
    simp only [sum_insert h]
    exact (H a (mem_insert_self _ _)).add (ih (fun i hi=>H i (mem_insert_of_mem hi)))

theorem exact_multimass_one_loop {K:ℕ}(m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))
    (v:Fin K→RealSix)(p:RealSix)(reg:∀i,p≠v i):
    Tendsto (fun B=>weakSplit m e v p B/B^4) (𝓝[≠]0)
      (𝓝 (∑i:Fin K,(m i:ℝ)/(16*Real.pi^2*(rootM p (v i))^4))):=by
  have s:=finite_limit (univ:Finset (Fin K))
     (fun i B=>(m i:ℝ)*(singleRoot (rootM p (v i)) B/B^4))
     (fun i=>(m i:ℝ)*(1/(16*Real.pi^2*(rootM p (v i))^4)))
     (fun i _=>(true_weak_quartic (rootM_pos (reg i))).const_mul (m i:ℝ))
  convert s using 1
  · funext B
    rw [weakSplit_sum,sum_div]
    apply sum_congr rfl
    intro i _
    ring
  · congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem actual_multistack_one_loop_dictionary {K:ℕ}{gs α:ℝ}(gp:0<gs)(ap:0<α)
    (m:Fin K→ℕ)(e:BlockColor m≃Fin (rankTotal m))(v:Fin K→RealSix)(p:RealSix)
    (reg:∀i,p≠v i):
    Tendsto (fun B=>(probeMagDiff gs α m v p B-weakSplit m e v p B)/B^4)
      (𝓝[≠]0) (𝓝 0) ∧
    Tendsto (fun B=>weakSplit m e v p B/B^4) (𝓝[≠]0)
      (𝓝 (∑i:Fin K,(m i:ℝ)/(16*Real.pi^2*(rootM p (v i))^4))):=by
  have W:=exact_multimass_one_loop m e v p reg
  have M:=(actual_multistack_quartic gp ap m v p reg).1
  exact ⟨by simpa [sub_div] using M.sub W,W⟩

#print axioms original_split_probe_mass
#print axioms actual_charged_split_root_count
#print axioms actual_multistack_one_loop_dictionary
end AdS5CFT4.Moduli.Multi
