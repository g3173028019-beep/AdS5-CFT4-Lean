import AdS5CFT4.Moduli.CoulombMultiPhotonSpectrum
import AdS5CFT4.Moduli.CoulombMultiPhotonPairs
import AdS5CFT4.Moduli.D3SchwingerQuartic
/-! Finite sum of genuinely independent complex massive W root
one-loop proper-time determinants on an arbitrary diagonal magnetic
Cartan background. Each physical charge is the actual difference
of two diagonal magnetic fields; no factor of two for conjugacy.
Only separated roots and small common field amplitude are used. -/
noncomputable section
namespace AdS5CFT4.Moduli.MultiPhoton
open StaticForce Schwinger Real Set Filter Finset
open scoped Topology BigOperators

theorem zero_magnetic_root(M:ℝ):singleRoot M 0=0:=by
  simp [singleRoot,finite_supertrace]

theorem scaled_root_quartic {M:ℝ}(Mp:0<M)(b:ℝ):
    Tendsto (fun t:ℝ=>singleRoot M (t*b)/t^4) (𝓝[≠]0)
      (𝓝 (b^4/(16*π^2*M^4))):=by
  rcases eq_or_ne b 0 with rfl|bn
  · simp [zero_magnetic_root]
  · have H:Tendsto (fun t:ℝ=>t*b) (𝓝[≠]0) (𝓝[≠]0):=by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨by simpa using (tendsto_id.mul_const b : Tendsto _ (𝓝 (0:ℝ)) _).mono_left nhdsWithin_le_nhds,?_⟩
      filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with t ht
      exact mul_ne_zero ht bn
    have T:=((true_weak_quartic Mp).comp H).mul_const (b^4)
    rw [show 1/(16*π^2*M^4)*b^4=b^4/(16*π^2*M^4) by ring] at T
    apply T.congr'
    filter_upwards [self_mem_nhdsWithin (s:=({0}:Set ℝ)ᶜ)] with t ht
    simp only [Function.comp_apply]
    field_simp [show t≠0 from ht,bn] <;>ring

def mRoot {N:ℕ}(x:Positions N)(r:RootPair N):ℝ:=
  sqrt (massSq (displacement x r.1.1 r.1.2))
def bRoot {N:ℕ}(B:Fin N→ℝ)(r:RootPair N):ℝ:=bdiff B r.1.1 r.1.2

def multiroot {N:ℕ}(x:Positions N)(B:Fin N→ℝ)(t:ℝ):ℝ:=
  ∑ r:RootPair N,singleRoot (mRoot x r) (t*bRoot B r)

private theorem finite_limit {ι:Type*}(s:Finset ι)(f:ι→ℝ→ℝ)(L:ι→ℝ)
    (H:∀i∈s,Tendsto (f i) (𝓝[≠](0:ℝ)) (𝓝 (L i))):
    Tendsto (fun t:ℝ=>∑i∈s,f i t) (𝓝[≠]0) (𝓝 (∑i∈s,L i)):=by
  classical
  induction s using Finset.induction_on with
  | empty=>simp
  | @insert i s h ih=>
    simp only [sum_insert h]
    exact (H i (mem_insert_self _ _)).add (ih (fun j hj=>H j (mem_insert_of_mem hj)))

theorem finite_multiroot_quartic {N:ℕ}(x:Positions N)(B:Fin N→ℝ)
    (sep:∀r:RootPair N,displacement x r.1.1 r.1.2≠0):
    Tendsto (fun t:ℝ=>multiroot x B t/t^4) (𝓝[≠]0)
      (𝓝 (∑r:RootPair N,(bRoot B r)^4/(16*π^2*(mRoot x r)^4))):=by
  have H(r:RootPair N):0<mRoot x r:=sqrt_pos.mpr (mass_pos (sep r))
  have T:=finite_limit (univ:Finset (RootPair N))
    (fun r t=>singleRoot (mRoot x r) (t*bRoot B r)/t^4)
    (fun r=>(bRoot B r)^4/(16*π^2*(mRoot x r)^4))
    (fun r _=>scaled_root_quartic (H r) (bRoot B r))
  simpa [multiroot,sum_div] using T

theorem common_photon_decouples {N:ℕ}(x:Positions N)(B:Fin N→ℝ)(s t:ℝ):
    multiroot x (fun a=>B a+s) t=multiroot x B t:=by
  unfold multiroot bRoot bdiff
  apply sum_congr rfl;intro r _
  congr 2;ring

theorem canonical_broot {N:ℕ}(g:ℝ)(B:Fin N→ℝ)(r:RootPair N):
    bRoot (fun a=>g*B a) r=
      StaticForce.dot (StaticForce.photonCharge g r.1.1 r.1.2) B:=by
  rw [StaticForce.photon_charge_pair]
  unfold bRoot bdiff;ring

theorem canonical_mroot {N:ℕ}(g:ℝ)(x:Positions N)(r:RootPair N):
    mRoot (fun a I=>g*x a I) r=physicalMass g x r.1.1 r.1.2:=rfl

#print axioms scaled_root_quartic
#print axioms finite_multiroot_quartic
#print axioms common_photon_decouples
#print axioms canonical_broot
end AdS5CFT4.Moduli.MultiPhoton
