import AdS5CFT4.SUSY.RChannelLowWeights
/-! Actual singlet projection of every degree-two reduced
R-polynomial, using the genuine weighted Legendre determinant
Gram already checked on the real polarization roots. Our
constant harmonic is −2, so its physical unit singlet is
−2 times the extracted coefficient. No pointwise choice of
polarization is substituted for the singlet projector. -/
noncomputable section
namespace AdS5CFT4.Protected.HiddenTen
open AdS5CFT4.SUSY.RChannel

def labels44:Finset Label:={(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)}
def polynomial44(A B C D E F:ℝ)(a b:ℝ):ℝ:=
 A+B*rs a b+C*rt a b+D*(rs a b)^2+E*rs a b*rt a b+F*(rt a b)^2
def polynomial44Coeff(A B C D E F:ℝ):Label→ℝ
 | (0,0)=> -A/2-B/12-C/12-D/40-E/120-F/40
 | (1,0)=>B/12-C/12+D/24-F/24
 | (1,1)=> -B/12-C/12-D/20-E/120-F/20
 | (2,0)=> -D/60+E/120-F/60
 | (2,1)=>D/40-F/40
 | (2,2)=> -D/120-E/120-F/120
 | _=>0

lemma expansion44(A B C D E F:ℝ):
 polynomial44 A B C D E F=finiteExpansion labels44 (polynomial44Coeff A B C D E F):=by
 funext a b
 norm_num [polynomial44,finiteExpansion,labels44,polynomial44Coeff,realHarm00,realHarm10,realHarm11,
   realHarm20,realHarm21,realHarm22]
 ring

theorem actual_singlet_projection44(A B C D E F:ℝ):
 -2*projection 0 0 (polynomial44 A B C D E F)=
 A+(B+C)/6+(D+F)/20+E/60:=by
 rw [expansion44,actual_projection _ _ (by decide)]
 · norm_num [labels44,polynomial44Coeff]
   ring
 · intro i h
   simp [labels44] at h
   rcases h with H|H|H|H|H|H <;>subst i <;>decide

#print axioms actual_singlet_projection44
end AdS5CFT4.Protected.HiddenTen
