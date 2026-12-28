import AdS5CFT4.Perturbative.TransferSpectralJet

/-! # Logarithmic transfer derivative on actual planar SYM cyclic traces

In the physical cyclic sector T(0)=1. For *every* word of length at least two
the same polynomial-color Hamiltonian extracted from the normal-ordered
commutator vertex equals L−T′(0), seam included. Finite-rank split terms are
not claimed to commute with the transfer matrix. -/
namespace AdS5CFT4.Perturbative.XXX
open Matrix
open scoped BigOperators
noncomputable section
set_option linter.unusedSimpArgs false
variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

private abbrev Ltr := (letter : Bool→Mat ι (Pol ι R))
private abbrev Z (p : Bool) := crossing (Ltr (ι:=ι) (R:=R)) p
private abbrev B (p : Bool) := marked (Ltr (ι:=ι) (R:=R)) p
private abbrev Cw (w : Word) := chain (Z (ι:=ι) (R:=R)) w
private abbrev Jw (w : Word) := rowJet (Ltr (ι:=ι) (R:=R)) w

theorem chain_letter (w : Word) : chain (Ltr (ι:=ι) (R:=R)) w=word w := by
  induction w with
  | nil=>rfl
  | cons p w ih=>simp [chain,word,ih,Ltr]

private theorem read_zero (w : Word) (h : w≠[]) : (Cw (ι:=ι) (R:=R) w).trace=obs w := by
  rw [zero_trace _ _ h,chain_letter];rfl

private theorem read_open (u v : Word) (p q : Bool) :
    ((Cw (ι:=ι) (R:=R) u*Z p)*(B q*Cw v)).trace=obs (q::p::(v++u)) := by
  calc
    _ = (Cw (ι:=ι) (R:=R) (u++q::p::v)).trace := by
      rw [←Matrix.mul_assoc,Matrix.mul_assoc (Cw u) (Z p) (B q),move_mark]
      simp [Cw,chain,Matrix.mul_assoc]
    _ = obs (u++q::p::v) := read_zero _ (by simp)
    _ = _ := by simpa using (obs_rotate (ι:=ι) (R:=R) u (q::p::v))

private theorem read_seam (u : Word) (f p : Bool) :
    (B (ι:=ι) (R:=R) f * Cw (u++[p])).trace=obs (f::p::u) := by
  calc
    _ = (Z (ι:=ι) (R:=R) p * (B f * Cw u)).trace := by
      simp only [Cw,chain_append,chain,Matrix.mul_one,←Matrix.mul_assoc]
      rw [Matrix.trace_mul_comm (_ * _),Matrix.mul_assoc]
    _ = (Cw (ι:=ι) (R:=R) (f::p::u)).trace := by
      rw [←Matrix.mul_assoc,move_mark,Matrix.mul_assoc]
      rfl
    _ = _ := read_zero _ (by simp)

private theorem circle (u v : Word) (p q : Bool) :
    (obs (p::q::(v++u)) : Pol ι R)=obs (u++p::q::v) := by
  simpa using (obs_rotate (ι:=ι) (R:=R) (p::q::v) u)

private theorem walk (f : Bool) (u : Word) (p : Bool) (v : Word) :
    (B (ι:=ι) (R:=R) f*Cw (u++p::v)).trace +
      ((Cw (ι:=ι) (R:=R) (f::u)*Z p)*Jw v).trace + scan (f::u) (p::v) =
      ((v.length:Pol ι R)+1)*obs ((f::u)++p::v) := by
  induction v generalizing u p with
  | nil =>
    rw [read_seam]
    simp only [Jw,rowJet,Matrix.mul_zero,Matrix.trace_zero,add_zero,scan,localBond,
      List.nil_append,List.length_nil,Nat.cast_zero,zero_add,one_mul]
    have h := obs_rotate (ι:=ι) (R:=R) [p] (f::u)
    simp only [List.cons_append,List.nil_append] at h
    simp only [List.cons_append]
    rw [←h]
    abel
  | cons q v ih =>
    change _ + ((Cw (ι:=ι) (R:=R) (f::u)*Z p)*(B q*Cw v+Z q*Jw v)).trace + _ = _
    rw [Matrix.mul_add,Matrix.trace_add,read_open,scan]
    simp only [List.cons_append,localBond]
    have I := ih (u++[p]) q
    have H : Cw (ι:=ι) (R:=R) (f::(u++[p]))=Cw (f::u)*Z p := by
      change Cw ((f::u)++[p])=_
      simp [Cw,chain,Matrix.mul_assoc]
    rw [H,Matrix.mul_assoc (Cw (f::u)*Z p) (Z q)] at I
    simp only [List.append_assoc,List.cons_append,List.nil_append] at I
    rw [←Matrix.mul_assoc (Cw (f::u)*Z p) (Z q)] at I
    rw [←Matrix.mul_assoc (Cw (f::u)*Z p) (Z q)]
    have h := circle (ι:=ι) (R:=R) (f::u) v p q
    simp only [List.cons_append] at h
    rw [h]
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
    linear_combination I

/-- Source-polynomial identity, not equality only after evaluating selected matrices. -/
theorem cyclic_jet (f p : Bool) (v : Word) :
    (Jw (ι:=ι) (R:=R) (f::p::v)).trace + planarH (f::p::v) =
     ((v.length:Pol ι R)+2)*obs (f::p::v) := by
  rw [planarH_scan]
  change (B (ι:=ι) (R:=R) f*Cw (p::v)+Z f*(B p*Cw v+Z p*Jw v)).trace + _ = _
  rw [Matrix.mul_add,Matrix.trace_add,Matrix.trace_add,scan]
  have h:=read_open (ι:=ι) (R:=R) [] v f p
  simp only [Cw,chain,Matrix.one_mul,List.append_nil] at h
  rw [h]
  have I:=walk (ι:=ι) (R:=R) f [] p v
  simp only [List.nil_append,List.cons_append] at I
  simp only [scan,localBond,List.append_nil,List.nil_append] at *
  change _ at I
  have e : Cw (ι:=ι) (R:=R) [f]=Z f := by simp [Cw,chain]
  rw [e,Matrix.mul_assoc] at I
  linear_combination I

/-- On the actual cyclic color readout (where T(0)=1), L−T′(0) is precisely
the planar one-loop operator normalized by λ/(8π²). -/
theorem transfer_planar_dilatation (n : ℕ) (x : Row (n+2)) :
    (planarH (rowWord (n+2) x) : Pol ι R)=
      ((n:Pol ι R)+2)*obs (rowWord (n+2) x) -
       ∑ y : Row (n+2),transferDerivative (Pol ι R) (n+2) x y * obs (rowWord (n+2) y) := by
  have h:=derivative_readout (Ltr (ι:=ι) (R:=R)) (n+2) x
  simp only [chain_letter] at h
  change (∑ y : Row (n+2),transferDerivative (Pol ι R) (n+2) x y * obs (rowWord (n+2) y))=_ at h
  rw [h]
  have c:=cyclic_jet (ι:=ι) (R:=R) x.1 x.2.1 (rowWord n x.2.2)
  simp only [length_rowWord] at c
  simp only [rowWord]
  linear_combination c

end
end AdS5CFT4.Perturbative.XXX
#print axioms AdS5CFT4.Perturbative.XXX.transfer_planar_dilatation
