import AdS5CFT4.Protected.GiantBIHopfActionVariable
import AdS5CFT4.Localization.MaximalGiantLimit

/-! Regular Cartesian normal first variations of the *maximum*
sphere giant, with arbitrary first jets in all four worldvolume
directions and arbitrary fixed F. The ordinary polar φ coordinate
collapses there. Reuse the genuine regular S⁵ embedding (x,y,r u)
with its smooth radius derivative, not a singular polar source.
The RR gauge regular at x=y=0 and the AdS radial WZ term are retained.
This establishes absence of transverse source at the maximum for
any fixed local Abelian field on the positive determinant branch. -/
noncomputable section
namespace AdS5CFT4.Protected.GiantBI.Embed
open Real Matrix Finset
open GiantFluct
open AdS5CFT4.Localization.MaximalGiantCartesian
open scoped Classical

structure NormalJets where
 x:ℝ
 y:ℝ
 dx:Four
 dy:Four
 ads:LocalMode

/-- Actual tangent of (x,y,r(x,y)u), allowing the normal fields
and S³ coordinates to vary simultaneously. -/
def sphereTangent(x y dx dy:ℝ)(u v:V4):V6:=
 AdS5CFT4.Localization.MaximalGiantCartesian.velocity x y dx dy u+
 AdS5CFT4.Localization.MaximalGiantCartesian.tangent x y v

theorem original_tangent(x y dx dy:ℝ)(S:0<radiusSq x y)(u v:V4)(j:Fin 2⊕Fin 4):
 HasDerivAt (fun t=>body (x+t*dx) (y+t*dy) (fun k=>u k+t*v k) j)
  (sphereTangent x y dx dy u v j) 0:=by
 rcases j with j|j
 · fin_cases j
   · simpa [body,sphereTangent,AdS5CFT4.Localization.MaximalGiantCartesian.velocity,AdS5CFT4.Localization.MaximalGiantCartesian.tangent] using
      ((hasDerivAt_id' (0:ℝ)).mul_const dx).const_add x
   · simpa [body,sphereTangent,AdS5CFT4.Localization.MaximalGiantCartesian.velocity,AdS5CFT4.Localization.MaximalGiantCartesian.tangent] using
      ((hasDerivAt_id' (0:ℝ)).mul_const dy).const_add y
 · have D:= (radiusJet S dx dy).mul (((hasDerivAt_id' (0:ℝ)).mul_const (v j)).const_add (u j))
   convert D using 1
   · funext t;rfl
   · simp [sphereTangent,AdS5CFT4.Localization.MaximalGiantCartesian.velocity,AdS5CFT4.Localization.MaximalGiantCartesian.tangent]

def scaledTangent(k:NormalJets)(u:V4)(v:Fin 4→V4)(s:ℝ)(i:Fin 4):V6:=
 sphereTangent (s*k.x) (s*k.y) (s*k.dx i) (s*k.dy i) u (v i)

lemma radius_at_zero(k:NormalJets):HasDerivAt (fun s=>sqrt (radiusSq (s*k.x) (s*k.y))) 0 0:=by
 have H:=radiusJet (x:=0) (y:=0) (by norm_num [radiusSq,square]) k.x k.y
 simpa [radialDot,radiusSq,square] using H

theorem scaledTangent_jet(k:NormalJets)(u:V4)(v:Fin 4→V4)(i:Fin 4)(j:Fin 2⊕Fin 4):
 HasDerivAt (fun s=>scaledTangent k u v s i j)
  (Sum.elim ![k.dx i,k.dy i] (fun _=>0) j) 0:=by
 rcases j with j|j
 · fin_cases j
   · simpa [scaledTangent,sphereTangent,AdS5CFT4.Localization.MaximalGiantCartesian.velocity,AdS5CFT4.Localization.MaximalGiantCartesian.tangent] using
       ((hasDerivAt_id' (0:ℝ)).mul_const (k.dx i))
   · simpa [scaledTangent,sphereTangent,AdS5CFT4.Localization.MaximalGiantCartesian.velocity,AdS5CFT4.Localization.MaximalGiantCartesian.tangent] using
       ((hasDerivAt_id' (0:ℝ)).mul_const (k.dy i))
 · have Q:HasDerivAt (fun s:ℝ=>s^2*(radialDot k.x k.y (k.dx i) (k.dy i))) 0 0:=(jet_eps2 _).first
   have R:=radius_at_zero k
   have A:HasDerivAt (fun s:ℝ=>-((s^2*radialDot k.x k.y (k.dx i) (k.dy i))/sqrt (radiusSq (s*k.x) (s*k.y)))*u j) 0 0:=by
    convert ((Q.div R (by norm_num [radiusSq,square])).neg).mul_const (u j) using 1
    simp [radiusSq,square]
   have B:=R.mul_const (v i j)
   have D:=A.add B
   convert D using 1
   · funext s
     simp only [scaledTangent,sphereTangent,AdS5CFT4.Localization.MaximalGiantCartesian.velocity,
       AdS5CFT4.Localization.MaximalGiantCartesian.tangent,Pi.add_apply,Sum.elim_inr]
     rw [show radialDot (s*k.x) (s*k.y) (s*k.dx i) (s*k.dy i)=s^2*radialDot k.x k.y (k.dx i) (k.dy i) by unfold radialDot;ring]
     ring
   · simp

lemma scaledTangent_base(k:NormalJets)(u:V4)(v:Fin 4→V4)(i:Fin 4):
 scaledTangent k u v 0 i=Sum.elim (fun _=>0) (v i):=by
 funext j
 rcases j with j|j
 · fin_cases j <;>simp [scaledTangent,sphereTangent,AdS5CFT4.Localization.MaximalGiantCartesian.velocity,AdS5CFT4.Localization.MaximalGiantCartesian.tangent]
 · simp [scaledTangent,sphereTangent,AdS5CFT4.Localization.MaximalGiantCartesian.velocity,AdS5CFT4.Localization.MaximalGiantCartesian.tangent,radialDot,radiusSq,square]

def sphereGram(k:NormalJets)(u:V4)(v:Fin 4→V4)(s:ℝ)(i j:Fin 4):ℝ:=
 dot6 (scaledTangent k u v s i) (scaledTangent k u v s j)

theorem sphereGram_first(k:NormalJets)(u:V4)(v:Fin 4→V4)(i j:Fin 4):
 HasDerivAt (fun s=>sphereGram k u v s i j) 0 0:=by
 have D(r:Fin 2⊕Fin 4):HasDerivAt (fun s=>scaledTangent k u v s i r*scaledTangent k u v s j r) 0 0:=by
  have H:=(scaledTangent_jet k u v i r).mul (scaledTangent_jet k u v j r)
  rw [scaledTangent_base,scaledTangent_base] at H
  change HasDerivAt (fun s=>scaledTangent k u v s i r*scaledTangent k u v s j r) _ 0 at H
  rcases r with r|r <;>simpa using H
 have H:=HasDerivAt.sum (u:=univ) (fun r _=>D r)
 convert H using 1
 · funext s;simp [sphereGram,dot6,Finset.sum_apply]
 · simp

/-- AdS part of the earlier independently verified induced metric.
Set only its S⁵ perturbations to zero, and subtract its static S³
term. All original four Cartesian AdS normal jets are retained. -/
def adsMode(k:NormalJets):LocalMode:=⟨0,fun _=>0,fun _=>0,k.ads.Y,k.ads.dY⟩
def fullMetric(k:NormalJets)(u:V4)(v:Fin 4→V4)(s:ℝ)(i j:Fin 4):ℝ:=
 metric (π/2) (adsMode k) s i j-gi i j+sphereGram k u v s i j

lemma fullMetric_first(k:NormalJets)(u:V4)(v:Fin 4→V4)(i j:Fin 4):
 HasDerivAt (fun s=>fullMetric k u v s i j) 0 0:=by
 have D:=(actual_metric_jet (π/2) (adsMode k) i j).first
 have Q:HasDerivAt (fun s=>metric (π/2) (adsMode k) s i j) 0 0:=by
  simpa [metricData,adsMode,sin_pi_div_two,cos_pi_div_two] using D
 have H:=(Q.sub_const (gi i j)).add (sphereGram_first k u v i j)
 convert H using 1
 · rfl
 · simp

theorem fullMetric_base(k:NormalJets)(u:V4)(v:Fin 4→V4)(V:∀i j,dot4 (v i) (v j)=gi i j)(i j:Fin 4):
 fullMetric k u v 0 i j=gi i j-ti i*ti j:=by
 unfold fullMetric sphereGram
 rw [scaledTangent_base,scaledTangent_base]
 have E:dot6 (Sum.elim (fun _=>0) (v i)) (Sum.elim (fun _=>0) (v j))=dot4 (v i) (v j):=by
  unfold dot6 dot4
  rw [Fintype.sum_sum_type]
  simp
 rw [E,V,actual_maximal_pullback]
 ring

#print axioms original_tangent
#print axioms fullMetric_first
end AdS5CFT4.Protected.GiantBI.Embed
