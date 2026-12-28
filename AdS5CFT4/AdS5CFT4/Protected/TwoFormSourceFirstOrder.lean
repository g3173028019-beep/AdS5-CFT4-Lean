import AdS5CFT4.Protected.TwoFormSourceHodge
/-! The actual first-order Euclidean massive two-form PDE for the
inverted chiral transverse polarization. The source is the exact
bulk inversion pullback, its three-coordinate curl is already derived,
and the ten Hodge components use the true complement/orientation
rows. With Euclidean star the two signed masses are ±n/L; relating
them to the Lorentzian i* d branch uses the usual Wick rotation of
chiral boundary polarizations, not an identification of real forms. -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.TwoFormSource
open Real VectorExchange MaxwellSource ProcaSource
def chiralSource(n:ℕ)(C ε:ℝ)(x:V)(a b:Five):ℝ:=
 lower n C 0 1 2 x a b+ε*lower n C 0 3 4 x a b
def chiralPulled(n:ℕ)(C ε:ℝ)(x:V)(a b:Five):ℝ:=
 pulled n C 1 2 x a b+ε*pulled n C 3 4 x a b
def chiralCurl(n:ℕ)(C ε:ℝ)(x:V)(a b c:Five):ℝ:=
 dir (fun y=>chiralPulled n C ε y b c) x a-dir (fun y=>chiralPulled n C ε y a c) x b+
 dir (fun y=>chiralPulled n C ε y a b) x c
lemma actual_chiral_source(n:ℕ)(C ε:ℝ){x:V}(hz:0<x 0)(a b:Five):
 chiralPulled n C ε x a b=chiralSource n C ε x a b:=by
 unfold chiralPulled chiralSource
 rw [pulled_original n C hz,pulled_original n C hz]
lemma chiral_dir(n:ℕ)(C ε:ℝ){x:V}(hz:0<x 0)(a b m:Five):
 dir (fun y=>chiralPulled n C ε y a b) x m=
 dir (fun y=>pulled n C 1 2 y a b) x m+ε*dir (fun y=>pulled n C 3 4 y a b) x m:=by
 unfold dir chiralPulled
 have A:=(pulledD n C hz 1 2 a b m).add ((pulledD n C hz 3 4 a b m).const_mul ε)
 have E:(fun t=>pulled n C 1 2 (seg x m t) a b+ε*pulled n C 3 4 (seg x m t) a b)=
    (fun t=>pulled n C 1 2 (seg x m t) a b)+(fun t=>ε*pulled n C 3 4 (seg x m t) a b):=by funext t;rfl
 rw [E,A.deriv,(pulledD n C hz 1 2 a b m).deriv,(pulledD n C hz 3 4 a b m).deriv]
lemma chiral_curl_read(n:ℕ)(C ε:ℝ){x:V}(hz:0<x 0)(a b c:Five):
 chiralCurl n C ε x a b c=curl3 n C 1 2 x a b c+ε*curl3 n C 3 4 x a b c:=by
 unfold chiralCurl curl3
 simp_rw [chiral_dir n C ε hz]
 ring
/-- For either Euclidean chiral boundary polarization ε=±1, the
actual source after inversion solves the signed first-order equation.
The factor z/L is the Hodge metric weight on 3-forms. -/
theorem original_first_order(n:ℕ)(C ε L:ℝ)(hε:ε^2=1){x:V}(hz:0<x 0)(hL:0<L)(k:Fin 10):
 x 0/L*(rowSign k:ℝ)*chiralCurl n C ε x (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2=
 -(ε*(n:ℝ)/L)*chiralSource n C ε x (rowPair k).1 (rowPair k).2:=by
 rw [←actual_chiral_source n C ε hz,chiral_curl_read n C ε hz,
  actual_curl n C hz,actual_curl n C hz,actual_ref3,actual_ref3]
 unfold chiralPulled pulled
 simp_rw [actual_ref2]
 have H:=qpos hz (a:=0) rfl
 have E:(rowSign k:ℝ)*ref3 x 1 2 (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2=
   - ref2 x 3 4 (rowPair k).1 (rowPair k).2:=reflection_12 hz k
 have F:(rowSign k:ℝ)*ref3 x 3 4 (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2=
   - ref2 x 1 2 (rowPair k).1 (rowPair k).2:=reflection_34 hz k
 have S:(rowSign k:ℝ)*ref3 x 1 2 (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2+
     ε*((rowSign k:ℝ)*ref3 x 3 4 (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2)=
   -ε*(ref2 x 1 2 (rowPair k).1 (rowPair k).2+ε*ref2 x 3 4 (rowPair k).1 (rowPair k).2):=by
   rw [E,F];linear_combination ref2 x 3 4 (rowPair k).1 (rowPair k).2*hε
 calc _=C*(n:ℝ)*ProcaSource.scale n x 0/(L*(Q x 0)^2)*
      ((rowSign k:ℝ)*ref3 x 1 2 (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2+
       ε*((rowSign k:ℝ)*ref3 x 3 4 (rowTriple k).1 (rowTriple k).2.1 (rowTriple k).2.2)):=by
       unfold inverse;field_simp [H.ne',hz.ne',hL.ne'] <;>ring
      _=_:=by rw [S];field_simp [H.ne',hL.ne'] <;>ring

end AdS5CFT4.Protected.Witten.TwoFormSource
#print axioms AdS5CFT4.Protected.Witten.TwoFormSource.original_first_order
