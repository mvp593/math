/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.SharpSeed
import Submission.OAI.Combinatorics.Sensitivity.InitialPredicates

namespace OAI.Paper320.SharpSeed3

/-!
# Sharp seed with `M = 3*10^7`, `r = 223`, depth `d = 19`, `tc = 16`

Improvement on `SharpSeed2` (which used `tc = 15`, `M = 10^6`, `r = 79`,
`d = 15`, certified `228/113 ≈ 2.017699`).  This file reuses the upstream
`tc = 16` recurrences (`tower_four_recurrences`) directly, with a larger
`M`, a deeper tower, and an improved initial zero-side bound
`sideSensitivity (initialFamily d M) false ≤ d + 1` (upstream states
`≤ d + 2`; its proof via `ballPredicate_sensitivityAt_zero_le` actually
gives `(d - q.val) + 1 ≤ d + 1`).  The initial profile is therefore
`p0 = (d + 1, (d + 2) * M, 0, 0) = (20, 21 * M, 0, 0)` at `d = 19`.

DEVIATION from the originally requested `r = 152`: `152` does NOT satisfy
the upstream labeling condition `(2*M^2+1)^16 < r^104` for `M = 3*10^7`
(`152^104 < (2*9*10^14+1)^16`; the least such `r` is `223`, verified by
exact integer arithmetic).  We therefore use `r = 223`, giving
`log B / log A ≈ 2.018700`, certified as `A^216 < B^107`
(`216/107 ≈ 2.018692`), still improving on `SharpSeed2`'s `228/113`.
-/

noncomputable section
open scoped Classical

/-- **Improved initial zero-side bound** `≤ d + 1` (upstream: `≤ d + 2`).
Copy of `initialFamily_side_zero` from `InitialPredicates.lean`, with only
the final `omega` step tightened:`ballPredicate_sensitivityAt_zero_le`
gives `sensitivityAt ≤ (d - q.val) + 1 ≤ d + 1`. -/
theorem initialFamily_side_zero_sharp (d M : ℕ) :
    sideSensitivity (initialFamily d M) false ≤ d + 1 := by
  apply sideSensitivity_le
  intro q x hx
  have hs : ∀ a b : Fin M, a ≠ b →
      2 * ((d - q.val) + 1) < hammingDist (blockCenter (L := d + 2) a) (blockCenter b) := by
    intro a b hab
    rw [hammingDist_blockCenter a b hab]
    omega
  exact (ballPredicate_sensitivityAt_zero_le blockCenter (d - q.val) hs x hx).trans
    (by omega)

/-! ## Sharp profile bounds (upstream `tc = 16`, improved `p0`) -/

theorem sharp_profile_bounds3 {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) (hr : 0 < r) :
    ∀ n ≤ d,
      towerSide T.toTournament A.label (constructionBase d M) (d + 1) n false ≤
        (SharpSeed.iterateProfile (M ^ 2) r 16 3 3 1 (d + 1, (d + 2) * M, 0, 0) n).1 ∧
      towerSide T.toTournament A.label (constructionBase d M) (d + 1) n true ≤
        (SharpSeed.iterateProfile (M ^ 2) r 16 3 3 1 (d + 1, (d + 2) * M, 0, 0) n).2.1 ∧
      towerJoint T.toTournament A.label (constructionBase d M) (d + 1) n false ≤
        (SharpSeed.iterateProfile (M ^ 2) r 16 3 3 1 (d + 1, (d + 2) * M, 0, 0) n).2.2.1 ∧
      towerJoint T.toTournament A.label (constructionBase d M) (d + 1) n true ≤
        (SharpSeed.iterateProfile (M ^ 2) r 16 3 3 1 (d + 1, (d + 2) * M, 0, 0) n).2.2.2 := by
  have hstep (n : ℕ) (hn : n < d) := tower_four_recurrences T A (constructionBase d M)
    (d + 1) n (by omega) hr (construction_base_nested d M)
  apply SharpSeed.profile_le_iterate
    (S := towerSide T.toTournament A.label (constructionBase d M) (d + 1))
    (J := towerJoint T.toTournament A.label (constructionBase d M) (d + 1))
    (p₀ := (d + 1, (d + 2) * M, 0, 0))
  · simpa only [towerSide_zero, constructionBase, baseExtension_same] using
      initialFamily_side_zero_sharp d M
  · simpa only [towerSide_zero, constructionBase, baseExtension_same] using
      initialFamily_side_one d M
  · simpa only [towerJoint_zero, constructionBase, baseExtension_same] using
      (initialFamily_joint d M false).le
  · simpa only [towerJoint_zero, constructionBase, baseExtension_same] using
      (initialFamily_joint d M true).le
  · intro n hn; simpa using (hstep n hn).2.2.1
  · intro n hn; exact (hstep n hn).1
  · intro n hn; exact (hstep n hn).2.2.2
  · intro n hn; exact (hstep n hn).2.1

theorem sharp_terminalPredicate_sensitivityAt3 {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) (hr : 0 < r) :
    (∀ x, terminalPredicate d T A x = false →
      sensitivityAt (terminalPredicate d T A) x ≤
        (SharpSeed.iterateProfile (M ^ 2) r 16 3 3 1 (d + 1, (d + 2) * M, 0, 0) d).1) ∧
    (∀ x, terminalPredicate d T A x = true →
      sensitivityAt (terminalPredicate d T A) x ≤
        (SharpSeed.iterateProfile (M ^ 2) r 16 3 3 1 (d + 1, (d + 2) * M, 0, 0) d).2.1) := by
  have hs := sharp_profile_bounds3 d T A hr d (le_refl d)
  have he : d + 1 - d = 1 := by omega
  simp only [towerSide] at hs
  rw [he] at hs
  exact ⟨fun x hx => (sensitivityAt_le_sideSensitivity _ false 0 x hx).trans hs.1,
    fun x hx => (sensitivityAt_le_sideSensitivity _ true 0 x hx).trans hs.2.1⟩

theorem sharp_finalBoolean_sensitivity3 {M r : ℕ} (d : ℕ) (T : RegularTournament M)
    (A : GoodLabeling T.toTournament r) (hr : 0 < r) :
    sensitivity (finalBoolean d T A) ≤
      max (M * (SharpSeed.iterateProfile (M ^ 2) r 16 3 3 1 (d + 1, (d + 2) * M, 0, 0) d).1)
        (SharpSeed.iterateProfile (M ^ 2) r 16 3 3 1 (d + 1, (d + 2) * M, 0, 0) d).2.1 := by
  obtain ⟨h₀, h₁⟩ := sharp_terminalPredicate_sensitivityAt3 d T A hr
  have h := sensitivity_orCopies_le (K := Fin M) (terminalPredicate d T A) _ _ h₀ h₁
  simpa only [finalBoolean, Fintype.card_fin] using h

/-! ## Concrete seed: `M = 3*10^7`, `r = 223`, depth `d = 19`, `tc = 16` -/
namespace Concrete
def p0 : ℕ × ℕ × ℕ × ℕ := (20, 630000000, 0, 0)
def p1 : ℕ × ℕ × ℕ × ℕ := (630000320, 18000140490000000, 320, 140490000000)
def p2 : ℕ × ℕ × ℕ × ℕ := (18000572040005120, 567004302031329270000000, 431550005120, 4302031329270000000)
def p3 : ℕ × ℕ × ℕ × ℕ := (567017496134469720081920, 16200641277963960986427210000000, 13194103140450081920, 514836963960986427210000000)
def p4 : ℕ × ℕ × ℕ × ℕ := (16202194861135782097224361310720, 510319359264027734037027973267830000000, 1553583171821110797151310720, 15487435831391037027973267830000000)
def p5 : ℕ × ℕ × ℕ × ℕ := (510366080806639685320625448661100971520, 14582089176239319765686615436886038726090000000, 46721542611951283597475393270971520, 1512026071754877902126436886038726090000000)
def p6 : ℕ × ℕ × ℕ × ℕ := (14586633420311877305627959877551333481975544320, 459332724531862018156870651910233299954635918070000000, 4544244072557539941344440665294755885544320, 45301194237057523545475969186299954635918070000000)
def p7 : ℕ × ℕ × ℕ × ℕ := (459468861500707915717543969865150240639879383888709120, 13128072509478260180295212871951576115803879771809729610000000, 136136968845897560673317954916940685243465818709120, 4192250862872391177258978754141262322879771809729610000000)
def p8 : ℕ × ℕ × ℕ × ℕ := (13140656613568661365153641288917517745176369325309060659345920, 413524902910806737797809778711105661777365269765027321569703030000000, 12584104090401184858428416965941629372489553499331049345920, 125450832130921456626191991895691818192943502027321569703030000000)
def p9 : ℕ × ℕ × ℕ × ℕ := (413901465657705319266270197145053359912228023093018491223782669534720, 11826683168265144338540806071606418547221308745233312194504038043775690000000, 376562746898581468460418433947698134862753327991169654079639534720, 11417909734710176275114486850000042997816950604555545504038043775690000000)
def p10 : ℕ × ℕ × ℕ × ℕ := (11860943519892725390651257792479572997068518192695348319312011755625472555520, 372513956442281310466830672030301992152341251135566829130023776981731761978870000000, 34260351627581052110451720873154449847209447462036124807973711849782555520, 341543822555246448801871190306896552712508347042239717291049981731761978870000000)
def p11 : ℕ × ℕ × ℕ × ℕ := (373538777685043368096842536021347361483646729272984631407470035919115137923040888320, 10674932238515739480318366116471478454705916345524816718783706575365192226150921288010000000, 1024821242762057630011863991045369331305478137417802277446258937383375944170888320, 30917387077109575631640652025701762206738474814835743730072335967071226150921288010000000)
def p12 : ℕ × ℕ × ℕ × ℕ := (10767690376367511167907177622029160082883915508316992317728026102786980610445891920694213120, 336187280426428220297062393414856598474977455765031220300851321093769930568603231143447226230000000, 92758137851771687588811505557681628177999162792175598944319527421788384294970632684213120, 924719628375040876914788587584805537870329743021074083829921810211344787620231143447226230000000)
def p13 : ℕ × ℕ × ℕ × ℕ := (338961611594599364807985445692452967555149771136742575624218170172821609523153691708059636027409920, 9690996308494295144609586104739975587616983877457928687917350582352886460095819527145336796731449290000000, 2774331168171144510923052277596369080172315371711355323366849079051678954550460564612409797409920, 83557293830129612323056599915644978381659166485593641012014664524213456559990367936336796731449290000000)
def p14 : ℕ × ℕ × ℕ × ℕ := (9941673613370469495168592832254041602009442259311047798834604563416249594921543001413414515879973598558720, 305067611527316222555004149060909027814190832610472991179893758724719313264518923905008225834774599113191670000000, 250677304876174350559006727514066014392458381853119110917253981063363134825723474268077719148524308558720, 2499059143530824287647994987538089186711122421944892909127569740326375752776015875905722227774599113191670000000)
def p15 : ℕ × ℕ × ℕ × ℕ := (312564948024686509345460056721008611438989832027383818884041249299371455182840490277413415132730650532344256939520, 8947574282110793137169363314953878024521700597935615154428177223382820247836246688992103881126337393438450241742410000000, 7497336497370286790455907660099583624798999416910827704147490574652141918321566372405189297956051419152586939520, 225677604465927507020735820687899995666415108223479335302561699265222433750009114561300764068033032438450241742410000000)
def p16 : ℕ × ℕ × ℕ × ℕ := (9624612096547744053215720304378485547658728946443365598476964465838476339029556958123850611945078614444209484477751032320, 281310448531282769117783639816926985009890317163878776637816561852955124033471708732683718858623076652348568019971908557430000000, 677037814436950916046356989424607523137028348507750444048787242455656091193310269131746730818741221005759242735341032320, 6749598156698168818279905662108859977118567814453084575912179000707742095404677218176315607325937450476065019971908557430000000)
def p17 : ℕ × ℕ × ℕ × ℕ := (301559396995170820336528208254778434997014783146901173459402674486509803735307164860123995662210680125034594187239385873736517120, 8662213619122992123951661539692316167610513257339756583596458252347921914119260726502512939219876225945882009760644382823608306890000000, 20248948463888051218744568437851449987124465983022396821586112633554679701835456127440276803587603472686026167267477316306517120, 609396765223278300499234556233825945540982719197702944611098751303383691066638706409619446206172571851276792192475382823608306890000000)
def p18 : ℕ × ℕ × ℕ × ℕ := (10490408739743178948182490592845126080688421367169395767848529856700864771476036610646009039822324536870594386891577527124607207344273920, 271405388969290802730119028649823942883818681976667442879180549048049096948363296969253606156375058144929520700203623910060235072652436470000000, 1828195120620186824230829053152809913077908109829639184252071604352942857356775884143496100602448310924712377130933144300998900454273920, 18225985291136310524113752814589656374917396529176543905145643380389485318238759109838259183614289157815809482228906208373235072652436470000000)
def p19 : ℕ × ℕ × ℕ × ℕ := (326083512689239570193323458013442397530588162578938949304949764765695260116915917915354154043362562775569539076400532800420374284325063388382720, 9441428389170601205213250350104002383358842322018536987903438928293216009277052434596632279394264954821501267485535919820278430042267729493332810000000, 54678123719948767463204429363618454646769480602271506425769215717646163168552620946100547886987504630640018376196908890360139211672626918382720, 1645436131959908293656754964380917832509380390412756062666626501180086286569717780744370634096376351470207458700955975279030953841267729493332810000000)
def A : ℕ := 9782505380677187105799703740403271925917644877368168479148492942970857803507477537460624621300876883267086172292015984012611228529751901651481600000000
def B : ℕ := 63741181081981063695764967574156657640837864553440258934008232366086520005219157344199994170829446185164177217682571984377014735476646900935931496484971631073053601096195942297090776368867517440830537695411200197747070336000036619827840000005086087200000000498636000000000030780000000000000900000000000000
theorem step_p0 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p0 = p1 := by decide
theorem step_p1 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p1 = p2 := by decide
theorem step_p2 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p2 = p3 := by decide
theorem step_p3 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p3 = p4 := by decide
theorem step_p4 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p4 = p5 := by decide
theorem step_p5 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p5 = p6 := by decide
theorem step_p6 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p6 = p7 := by decide
theorem step_p7 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p7 = p8 := by decide
theorem step_p8 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p8 = p9 := by decide
theorem step_p9 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p9 = p10 := by decide
theorem step_p10 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p10 = p11 := by decide
theorem step_p11 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p11 = p12 := by decide
theorem step_p12 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p12 = p13 := by decide
theorem step_p13 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p13 = p14 := by decide
theorem step_p14 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p14 = p15 := by decide
theorem step_p15 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p15 = p16 := by decide
theorem step_p16 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p16 = p17 := by decide
theorem step_p17 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p17 = p18 := by decide
theorem step_p18 : SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1 p18 = p19 := by decide

theorem iterate_nineteen :
    SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 (20, 21 * 30000000, 0, 0) 19 = p19 := by
  have h0 : ((20, 21 * 30000000, 0, 0) : ℕ × ℕ × ℕ × ℕ) = p0 := by decide
  rw [h0]
  have e1 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 1 = p1 := step_p0
  have e2 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 2 = p2 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 1) = p2
    rw [e1]; exact step_p1
  have e3 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 3 = p3 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 2) = p3
    rw [e2]; exact step_p2
  have e4 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 4 = p4 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 3) = p4
    rw [e3]; exact step_p3
  have e5 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 5 = p5 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 4) = p5
    rw [e4]; exact step_p4
  have e6 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 6 = p6 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 5) = p6
    rw [e5]; exact step_p5
  have e7 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 7 = p7 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 6) = p7
    rw [e6]; exact step_p6
  have e8 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 8 = p8 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 7) = p8
    rw [e7]; exact step_p7
  have e9 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 9 = p9 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 8) = p9
    rw [e8]; exact step_p8
  have e10 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 10 = p10 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 9) = p10
    rw [e9]; exact step_p9
  have e11 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 11 = p11 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 10) = p11
    rw [e10]; exact step_p10
  have e12 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 12 = p12 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 11) = p12
    rw [e11]; exact step_p11
  have e13 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 13 = p13 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 12) = p13
    rw [e12]; exact step_p12
  have e14 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 14 = p14 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 13) = p14
    rw [e13]; exact step_p13
  have e15 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 15 = p15 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 14) = p15
    rw [e14]; exact step_p14
  have e16 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 16 = p16 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 15) = p16
    rw [e15]; exact step_p15
  have e17 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 17 = p17 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 16) = p17
    rw [e16]; exact step_p16
  have e18 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 18 = p18 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 17) = p18
    rw [e17]; exact step_p17
  have e19 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 19 = p19 := by
    show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
      (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 18) = p19
    rw [e18]; exact step_p18
  show SharpSeed.stepProfile (30000000 ^ 2) 223 16 3 3 1
    (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1 p0 18) = p19
  rw [e18]; exact step_p18

theorem A_eq : A = max (30000000 * p19.1) p19.2.1 := by decide
theorem B_eq : B = 30000000 ^ 2 * (2 * 30000000 ^ 2 + 1) ^ 19 := by decide

set_option exponentiation.threshold 1000 in
theorem exponent_gap : A ^ 216 < B ^ 107 := by decide
theorem one_lt_A : 1 < A := by decide
theorem A_sq_lt_B : A ^ 2 < B := by decide
end Concrete

theorem sharp_seed_bounds3 :
    ∃ (n : ℕ) (f : (Fin n → Bool) → Bool),
      0 < n ∧ f (fun _ => false) = false ∧ (∃ x y, f x ≠ f y) ∧
      sensitivity f ≤ Concrete.A ∧
      Concrete.B ≤ blockSensitivityAt f (fun _ => false) ∧
      Concrete.A ^ 216 < Concrete.B ^ 107 := by
  have hM : (0 : ℕ) < 30000000 := by norm_num
  have hr : (0 : ℕ) < 223 := by norm_num
  obtain ⟨A⟩ := (regularCyclicTournament 30000000).toTournament.goodLabeling_exists_of_power_bound
    hr (by norm_num) (by decide)
  have hs0 : sensitivity (finalWitness 19 (regularCyclicTournament 30000000) A) ≤
      max (30000000 * (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1
          (19 + 1, (19 + 2) * 30000000, 0, 0) 19).1)
        (SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1
          (19 + 1, (19 + 2) * 30000000, 0, 0) 19).2.1 := by
    rw [finalWitness, sensitivity_reindex]
    exact sharp_finalBoolean_sensitivity3 19 (regularCyclicTournament 30000000) A hr
  have hs : sensitivity (finalWitness 19 (regularCyclicTournament 30000000) A) ≤ Concrete.A := by
    refine hs0.trans ?_
    have h19 : SharpSeed.iterateProfile (30000000 ^ 2) 223 16 3 3 1
        (19 + 1, (19 + 2) * 30000000, 0, 0) 19 = Concrete.p19 :=
      Concrete.iterate_nineteen
    rw [Concrete.A_eq, h19]
  have hb : Concrete.B ≤ blockSensitivityAt
      (finalWitness 19 (regularCyclicTournament 30000000) A) (fun _ => false) := by
    rw [Concrete.B_eq]
    exact finalWitness_blockSensitivity 19 (regularCyclicTournament 30000000) A hr
  have hbp : 0 < Concrete.B := by
    rw [Concrete.B_eq]; positivity
  have hnc : ∃ x y, finalWitness 19 (regularCyclicTournament 30000000) A x ≠
      finalWitness 19 (regularCyclicTournament 30000000) A y :=
    nonconstant_of_blockSensitivityAt_pos _ _ (hbp.trans_le hb)
  exact ⟨constructionDimension 19 30000000 223,
    finalWitness 19 (regularCyclicTournament 30000000) A,
    constructionDimension_pos hM hr,
    finalWitness_zero 19 _ A hr, hnc, hs, hb, Concrete.exponent_gap⟩

theorem sharp_seed_exponent_gt3 :
    ∃ α : ℝ, (216 : ℝ) / 107 < α ∧
      ∃ (n : ℕ → ℕ) (F : ∀ m : ℕ, (Fin (n m) → Bool) → Bool),
        (∀ m : ℕ, 1 ≤ m →
          0 < n m ∧ F m (fun _ => false) = false ∧
          (∃ x y : Fin (n m) → Bool, F m x ≠ F m y) ∧
          (sensitivity (F m) : ℝ) ^ α ≤
            (blockSensitivityAt (F m) (fun _ => false) : ℝ)) ∧
        Filter.Tendsto
          (fun m : ℕ => (blockSensitivityAt (F m) (fun _ => false) : ℝ))
          Filter.atTop Filter.atTop := by
  obtain ⟨n, f, hn, hf, hnc, hs, hb, hgap⟩ := sharp_seed_bounds3
  obtain ⟨hα2, hall, hlim⟩ := power_amplification f hf Concrete.A Concrete.B
    hs hb Concrete.one_lt_A Concrete.A_sq_lt_B
  have hα : (216 : ℝ) / 107 < Real.log (Concrete.B : ℝ) / Real.log (Concrete.A : ℝ) := by
    have hA1 : (1 : ℝ) < Concrete.A := by exact_mod_cast Concrete.one_lt_A
    have hlogA : (0 : ℝ) < Real.log (Concrete.A : ℝ) := Real.log_pos hA1
    apply (lt_div_iff₀ hlogA).mpr
    have hgapR : (Concrete.A : ℝ) ^ 216 < (Concrete.B : ℝ) ^ 107 := by
      exact_mod_cast hgap
    have h1 : Real.log ((Concrete.A : ℝ) ^ 216) < Real.log ((Concrete.B : ℝ) ^ 107) :=
      Real.log_lt_log (by positivity) hgapR
    rw [Real.log_pow, Real.log_pow] at h1
    push_cast at h1
    linarith
  refine ⟨Real.log (Concrete.B : ℝ) / Real.log (Concrete.A : ℝ), hα, _,
    fun m => iterateFin f m, ?_, hlim⟩
  intro m _
  obtain ⟨hn', hzero, hnc', hpow, _⟩ := hall m
  exact ⟨hn', hzero, hnc', hpow⟩

end

#print axioms sharp_seed_bounds3
#print axioms sharp_seed_exponent_gt3

end OAI.Paper320.SharpSeed3
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
