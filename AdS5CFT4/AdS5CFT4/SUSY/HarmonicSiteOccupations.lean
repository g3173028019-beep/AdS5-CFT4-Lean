import AdS5CFT4.SUSY.HarmonicIntegratedFiniteDegree
/-! Literal factorization of the actual pair bosonic-occupation
and exterior-occupation basis into two site occupations.
This is a bijective encoding, not a separate assumed tensor
symbolic Hilbert space. Fermion order remains the original
chosen exterior basis order; its parity is the occupied count. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical BigOperators

abbrev SiteOcc := (BI→ℕ) × (Fin 4→Bool)
def siteRead (s:Bool) (o:Occ):SiteOcc:=(fun q=>o.1 (s,q),fun q=>decide ((s,q)∈o.2))
def pairRead (u v:SiteOcc):Occ :=
  ((Finsupp.equivFunOnFinite.symm (fun q:Bool×BI=>if q.1 then v.1 q.2 else u.1 q.2)),
    univ.filter (fun q:Bool×Fin 4=>if q.1 then v.2 q.2 else u.2 q.2))

lemma pairRead_bos (u v:SiteOcc) (s:Bool) (q:BI):
    (pairRead u v).1 (s,q)=if s then v.1 q else u.1 q := by
  simp [pairRead]

lemma pairRead_fer (u v:SiteOcc) (s:Bool) (q:Fin 4):
    (s,q)∈(pairRead u v).2 ↔ (if s then v.2 q else u.2 q)=true := by
  simp [pairRead]

@[simp] theorem read_left (u v:SiteOcc):siteRead false (pairRead u v)=u := by
  apply Prod.ext
  · funext q
    exact pairRead_bos u v false q
  · funext q
    change decide ((false,q)∈(pairRead u v).2)=u.2 q
    cases h:u.2 q <;> simp [pairRead_fer,h]

@[simp] theorem read_right (u v:SiteOcc):siteRead true (pairRead u v)=v := by
  apply Prod.ext
  · funext q
    exact pairRead_bos u v true q
  · funext q
    change decide ((true,q)∈(pairRead u v).2)=v.2 q
    cases h:v.2 q <;> simp [pairRead_fer,h]

@[simp] theorem pair_of_sites (o:Occ):pairRead (siteRead false o) (siteRead true o)=o := by
  apply Prod.ext
  · apply Finsupp.ext
    rintro ⟨s,q⟩
    cases s <;> rw [pairRead_bos] <;> rfl
  · ext p
    rcases p with ⟨s,q⟩
    rw [pairRead_fer]
    cases s <;> simp [siteRead]

def siteEquiv:Occ≃SiteOcc×SiteOcc where
  toFun o:=(siteRead false o,siteRead true o)
  invFun p:=pairRead p.1 p.2
  left_inv:=pair_of_sites
  right_inv p:=by simp

def siteDegree (u:SiteOcc):ℕ := (∑q,u.1 q)+(univ.filter (fun q=>u.2 q)).card
def siteFermions (u:SiteOcc):ℕ := (univ.filter (fun q=>u.2 q)).card
def siteWeight (u:SiteOcc):ℤ := (∑q:Fin 2,(u.1 (.inl q):ℤ))-
  (∑q:Fin 2,(u.1 (.inr q):ℤ))+(siteFermions u:ℤ)

instance finiteSite (D:ℕ):Finite {u:SiteOcc // siteDegree u≤D} := by
  let code (u:{u:SiteOcc // siteDegree u≤D}):
      (BI→Fin (D+1))×(Fin 4→Bool) :=
    (fun q=>⟨u.val.1 q,Nat.lt_succ_of_le (by
      have W:=single_le_sum (f:=u.val.1) (fun _ _=>Nat.zero_le _) (mem_univ q)
      have H:=u.property
      unfold siteDegree at H
      omega)⟩,u.val.2)
  apply Finite.of_injective code
  intro u v H
  apply Subtype.ext
  apply Prod.ext
  · funext q
    exact congrArg (fun x:((BI→Fin (D+1))×(Fin 4→Bool))=>(x.1 q).val) H
  · exact congrArg (fun x:((BI→Fin (D+1))×(Fin 4→Bool))=>x.2) H

#print axioms siteEquiv
#print axioms finiteSite
end AdS5CFT4.SUSY.HarmonicPair
