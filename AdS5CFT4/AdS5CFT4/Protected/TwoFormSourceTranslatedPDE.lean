import AdS5CFT4.Protected.TwoFormSourceActualPDE
/-! Translation to an arbitrary actual boundary insertion. Radial
coordinate is unchanged, and each coordinate derivative is the
same real translated segment. Thus the first-order source equation
holds at all bulk points and arbitrary boundary locations. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TwoFormSource
open Real VectorExchange MaxwellSource ProcaSource TensorSource
def chiralSourceAt(n:ℕ)(C ε:ℝ)(a x:V)(i j:Five):ℝ:=
 lower n C a 1 2 x i j+ε*lower n C a 3 4 x i j
lemma lower_translate(n:ℕ)(C:ℝ){a:V}(ha:a 0=0)(x:V)(i j m l:Five):
 lower n C a i j x m l=lower n C 0 i j (x-a) m l:=by
 unfold lower TensorSource.reflectAt Q
 simp [ha]
lemma chiral_translate(n:ℕ)(C ε:ℝ){a:V}(ha:a 0=0)(x:V)(i j:Five):
 chiralSourceAt n C ε a x i j=chiralSource n C ε (x-a) i j:=by
 unfold chiralSourceAt chiralSource
 rw [lower_translate n C ha,lower_translate n C ha]
lemma segment_translation(x a:V)(q:Five)(t:ℝ):seg x q t-a=seg (x-a) q t:=by
 funext i;unfold seg;simp;ring
lemma source_dir_translate(n:ℕ)(C ε:ℝ){a:V}(ha:a 0=0)(x:V)(i j m:Five):
 dir (fun y=>chiralSourceAt n C ε a y i j) x m=dir (fun y=>chiralSource n C ε y i j) (x-a) m:=by
 unfold dir
 have H:(fun t=>chiralSourceAt n C ε a (seg x m t) i j)=fun t=>chiralSource n C ε (seg (x-a) m t) i j:=by
   funext t;rw [chiral_translate n C ε ha,segment_translation]
 rw [H]
def sourceCurlAt(n:ℕ)(C ε:ℝ)(a x:V)(i j k:Five):ℝ:=
 dir (fun y=>chiralSourceAt n C ε a y j k) x i-dir (fun y=>chiralSourceAt n C ε a y i k) x j+
 dir (fun y=>chiralSourceAt n C ε a y i j) x k
theorem massive_two_form_any_boundary(n:ℕ)(C ε L:ℝ)(hε:ε^2=1){a x:V}(ha:a 0=0)(hz:0<x 0)(hL:0<L)(k:Fin 10):
 x 0/L*(rowSign k:ℝ)*sourceCurlAt n C ε a x (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2=
 -(ε*(n:ℝ)/L)*chiralSourceAt n C ε a x (rowPair k).1 (rowPair k).2:=by
 have hp:0<(x-a) 0:=by simp [ha,hz]
 unfold sourceCurlAt
 rw [source_dir_translate n C ε ha,source_dir_translate n C ε ha,source_dir_translate n C ε ha,chiral_translate n C ε ha]
 simpa [sourceCurl3,ha] using actual_massive_two_form n C ε L hε hp hL k
end AdS5CFT4.Protected.Witten.TwoFormSource
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.massive_two_form_any_boundary
