import AdS5CFT4.SUSY.BMNMatrixMarkerCenter
/-! A selected nonzero fermionic cohomology class for every
N≥2 in the genuine SU(N) classical BMN trace complex:
the literal Tr(φ_0 ψ_1). Closure is the true Q trace variation;
nonexactness uses the commuting Cartan first-fermion readout
that kills all exacts and the actual traceless constraint ideal.
Not a claim about general high-charge or quantum cohomology. -/
noncomputable section
namespace AdS5CFT4.SUSY.BMNMatrix
open Finset Matrix
open scoped Classical BigOperators

def protectedWord (N:ℕ):Poly N:=trace (φP N 0*ψP N 1)
theorem protected_trace (N:ℕ):TraceAlg N (protectedWord N):=
  TraceAlg.trace (WordAlg.mul (WordAlg.letter (.inl (.inl 0))) (WordAlg.letter (.inl (.inr 1))))

lemma parity_phiP (N:ℕ) (m:Fl):matParity N (φP N m)=φP N m := by
  simpa [field,letterParity] using actual_field_parity N (.inl (.inl m))

theorem protected_cycle (N:ℕ):polyQ N (protectedWord N)=0:=by
  rw [protectedWord,Q_trace,mat_Q_prod,mat_Q_phi,zero_mul,zero_add,parity_phiP,mat_Q_psi]
  change trace (φP N 0*br (φP N 2) (φP N 0))=0
  unfold br
  rw [mul_sub,trace_sub,←mul_assoc (φP N 0) (φP N 2) (φP N 0),
    show φP N 0=liftColor (φ N 0) from matrix_phi_embed N 0,
    ←central_trace_cyclic,sub_self]

lemma protected_coeff (N:ℕ):
    (protectedWord N).coeff=Finsupp.single 0 (∑i:Fin N,∑j:Fin N,φ N 0 i j • ψ N (1,j,i)):=by
  have E0:protectedWord N=eEmbed N (trace (φE N 0*ψE N 1)):=by
    rw [protectedWord,φP,ψP,←map_mul]
    exact (AddMonoidHom.map_trace (eEmbed N) _).symm
  rw [E0]
  change Finsupp.single 0 (trace (φE N 0*ψE N 1))=_
  congr 1

lemma read1_psi (N:ℕ) (k:Label N):read1 N (ψ N k)=ev N (probeCov N (basis N k)):=by
  unfold read1 probe ψ
  rw [CliffordAlgebra.contractLeft_ι]
  simp [read0]
lemma read1_smul (N:ℕ) (r:R N) (e:E N):read1 N (r • e)=ev N r*read1 N e:=by
  rw [read1,map_smul,read0_smul]
  rfl
lemma read1_sum (N:ℕ) {I:Type*} (s:Finset I) (f:I→E N):
    read1 N (∑i∈s,f i)=∑i∈s,read1 N (f i):=by
  simp only [read1,read0,map_sum]

theorem protected_marker (N:ℕ) (H:2≤N):marker N (protectedWord N).coeff=2:=by
  rw [protected_coeff,marker_single,if_pos rfl,read1_sum]
  simp only [read1_sum,read1_smul,read1_psi,ev_phi,cartan,probe_read,true_and]
  have U(i j:Fin N):
      (if i=j then dir i else 0)*(if j=i then dir j else 0)=if j=i then dir i*dir i else 0:=by
    by_cases P:i=j
    · subst j;simp
    · simp [P,Ne.symm P]
  simp only [U,sum_ite_eq',sum_ite_eq,mem_univ,if_true]
  exact dir_square_sum H

def protectedSU (N:ℕ):SUletters N:=(centerRelations N).mkQ (protectedWord N).coeff
theorem protected_SU_trace (N:ℕ):SUtraceSector N (protectedSU N):=
  ⟨protectedWord N,protected_trace N,rfl⟩
theorem protected_SU_cycle (N:ℕ):SUQ N (protectedSU N)=0:=by
  have H:=congrArg AddMonoidAlgebra.coeff (protected_cycle N)
  change Q N (protectedWord N).coeff=0 at H
  rw [protectedSU,SUQ_read,H,map_zero]

theorem protected_SU_nonexact (N:ℕ) (H:2≤N):¬∃z:SUletters N,SUQ N z=protectedSU N:=by
  rintro ⟨z,J⟩
  obtain ⟨a,rfl⟩:∃a:A N,(centerRelations N).mkQ a=z:=(centerRelations N).mkQ_surjective z
  rw [SUQ_read,protectedSU] at J
  have E:(protectedWord N).coeff-Q N a∈centerRelations N:=by
    apply (Submodule.Quotient.mk_eq_zero (p:=centerRelations N)).mp
    change (centerRelations N).mkQ ((protectedWord N).coeff-Q N a)=0
    rw [map_sub,J,sub_self]
  have Z:=marker_center_ideal N H E
  change marker N ((protectedWord N).coeff-Q N a)=0 at Z
  rw [map_sub,protected_marker N H,marker_exact,sub_zero] at Z
  norm_num at Z

#print axioms protected_cycle
#print axioms protected_marker
#print axioms protected_SU_trace
#print axioms protected_SU_nonexact
end AdS5CFT4.SUSY.BMNMatrix
