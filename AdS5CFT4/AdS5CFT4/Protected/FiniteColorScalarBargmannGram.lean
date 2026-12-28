import AdS5CFT4.Protected.FiniteColorScalarHolomorphicBinding
noncomputable section
namespace AdS5CFT4.Protected.MultiFlavorJM
open Finset MvPolynomial
open AdS5CFT4.SUSY.FullMixed (Label Color Mix H scalarPairDensity gram)
open AdS5CFT4.Perturbative.BargmannTransport (gaussian_rename_isometry)
open scoped Classical BigOperators
variable {K N n:ℕ}
def scalarColorTag(K N:ℕ):Color K N↪(Label K 0×Fin N×Fin N) where
 toFun x:=(Sum.inl x.1,x.2)
 inj':=by
   rintro ⟨a,e⟩ ⟨b,f⟩ H
   change ((Sum.inl a,e):Label K 0×Fin N×Fin N)=(Sum.inl b,f) at H
   have A:a=b:=Sum.inl.inj (congrArg (fun z:Label K 0×Fin N×Fin N=>z.1) H)
   have B:e=f:=congrArg (fun z:Label K 0×Fin N×Fin N=>z.2) H
   exact Prod.ext A B
lemma scalar_literal_tag(a:Fin n→Label K 0)(s:P n):
 rename (scalarColorTag K N) (traceLiteral (N:=N) (scalarFlavor∘a) s)=traceLiteral (N:=N) a s:=by
 unfold traceLiteral wordLiteral
 simp only [map_sum,map_prod,rename_X]
 apply sum_congr rfl;intro u _
 apply prod_congr rfl;intro i _
 change X (Sum.inl (scalarFlavor (a i)),u i,u (s i))=X (a i,u i,u (s i))
 rw [scalar_flavor_read]
lemma actual_scalar_read_tag(a:Fin n→Label K 0)(v:P n→ℂ):
 rename (scalarColorTag K N) (scalarBargmannRead K N (scalarFockPacket N a v))=literalPacket N a v:=by
 rw [actual_scalar_bargmann_packet]
 unfold literalPacket
 simp only [map_sum,map_mul,rename_C,scalar_literal_tag]
theorem actual_scalar_bargmann_gram(a:Fin n→Label K 0)(v w:P n→ℂ):
 Gaussian.inner (scalarBargmannRead K N (scalarFockPacket N a v)) (scalarBargmannRead K N (scalarFockPacket N a w))=gram (scalarFockPacket N a v) (scalarFockPacket N a w):=by
 rw [actual_scalar_fock_packet,←actual_scalar_read_tag a v,←actual_scalar_read_tag a w,gaussian_rename_isometry]
theorem actual_Hhol_read(hN:0<N)(x:Mix K 0 N):
 AdS5CFT4.Perturbative.HolomorphicFterm.H (scalarBargmannRead K N x)=((N:ℂ)/2) • scalarBargmannRead K N (H (scalarPairDensity K) x):=by
 have R:=actual_scalar_H_bargmann hN x
 have C0:((N:ℂ)/2)*(2/(N:ℂ))=1:=by
   field_simp [show (N:ℂ)≠0 by exact_mod_cast hN.ne']
 have T:=congrArg (fun y:ScalarPoly K N=>((N:ℂ)/2) • y) R
 change ((N:ℂ)/2) • scalarBargmannRead K N (H (scalarPairDensity K) x)=((N:ℂ)/2) • ((2/(N:ℂ)) • AdS5CFT4.Perturbative.HolomorphicFterm.H (scalarBargmannRead K N x)) at T
 rw [smul_smul,C0,one_smul] at T
 exact T.symm
theorem actual_Hhol_eigen_read(hN:0<N)(x:Mix K 0 N)(e:ℝ)(E:H (scalarPairDensity K) x=(e:ℂ)•x):
 AdS5CFT4.Perturbative.HolomorphicFterm.H (scalarBargmannRead K N x)=C (((N:ℝ)*e/2:ℝ):ℂ)*scalarBargmannRead K N x:=by
 rw [actual_Hhol_read hN,E,map_smul,smul_smul,MvPolynomial.smul_eq_C_mul]
 congr 2;push_cast;ring
#print axioms actual_scalar_bargmann_gram
#print axioms actual_Hhol_read
#print axioms actual_Hhol_eigen_read
end AdS5CFT4.Protected.MultiFlavorJM
