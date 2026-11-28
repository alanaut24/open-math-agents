import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @alanaut24

/-!
For the sole repeated odd prime power 5^4, the remaining exponent classes are
excluded when the binary exponent is at least 128. The new argument handles
all exponents congruent to 2 modulo 4 by canceling the forced chain 313 -> 157
-> 79 and checking a finite search with a remaining multiplicity budget of two.
The large dyadic classes use the credited proof by @MatriX- in PR #39114.
The search soundness proof adapts @gregplumbly's PR #41247, based on @aroth01's
checker and @adammcarter's merged path bounds. Exact sources are cited below.
-/

/-!
Unchecked deterministic finite-search certificate for the virtual 5^2 ledger after cancellation of
{79,157,313} in the sole repeated-5^4 branch a = 2 modulo 4.

The checker and its soundness proof adapt the spent-ledger certificate from
@gregplumbly's PR #41247, itself based on @aroth01's checker and @adammcarter's
merged path/tail bounds. This instance changes the balance to128/125,
allows all unused simple targets, and removes the small-3-source exclusion.
A separate independent exact-integer checker verified all 1,269,563 nodes.
GitHub Lean checking remains required; no local Lean was downloaded.
-/

namespace Erdos1052Wall3Certificate

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
   B_nonneg one_add_le_B two_pow_of_no_odd_prime prime_dvd_prime_pow)

/-- The products of the sublists of a list. -/
def subProds : List ℕ → List ℕ
  | [] => [1]
  | c :: t => subProds t ++ (subProds t).map (fun d => c * d)

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => X.all (fun x => (x + 1) % c != 0))

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- A numerical accelerator only: every accepted gcd is checked as a proper divisor. -/
def witnessProduct : ℕ := 29354241403222275636809604151561344837454335538755891605195000207602901953000707891511699277662453658987647089509635586860717059421444243974250751964722248699960591211099581147197939006881710020593117850147967884674220527972869282597005926710841059452407162085326073654098596696959200161571668050428500426779027711972577361063180511044940011867984636339061734427437029650464022352918973372912934696222409785197104026546759564402467625480652260204644759339354422913545278391568114342248342315392518965706044339386176728587093447133218271525971930202011696129840187157801693371556025391949849185350280299469192729710126764448992748632461236953555149180829695283026775453419229301893580608434950916142588815075196096336773962693310489934463134539995119747221426555593299314222633899501372073153787764003128918261096428278275413725250156528704564164999383771093907646761535156756756281289771976847122049451324253334482188400511994950727885442974505242816757090700862520015166473601884373055062664807866642874101154621345838188668043612621289905856076909094567863475171930929506345590874698262492188839844412481590270296205531672441301390997556528918951668068046297084207933446131299009287575726173763648988400864007405409373447781490322383232845095028298425175841236702952399694836681980335427169082269814164678850085175759401741762383147354971618166627860229842037652561089180700856607845975028075797930116973374975258990105699157478952669556240436953553177665640859172042692945645766819170608094746802774443118999598335607669440143176046952336590135144697562477993289119029999623379783135513717081102901749189661715553894297928222280216720712173033828090311454165294726969712404572311770135120430176037308403204245262304935038128794168615176526841778159417972299751944734083505918447110678179039263971465208568596243199409264429008047156317599436995060726788994229134091949529864018201972260872850914763728780120366576123457640727278078047192367808802549715727326712627936475074843759336293148706859893383281344829247086073213541167733703377591671092069295176965403153607728023364056974828355657847729340923425268255073416677764254985581225808073604623326835139710188372104933279231134670372335459114231247874507975886151014470144797602166213182061258629484911127987288985510222908128424400042281910041642453170132360194078428450850825936225762234399766152403153317728563157226558660194731564183108815438650685354053839513865944470186104917112636514759875940213667429663795521658140347256700711491666535731218768593428236166186840384270366654604620465366798119982189027073003140313286422675131127267356728261258250008977702253702616103159672234227295509138170514754122255956864251327892252739623930308059754990584745893434443092730661149897220954334302421413594400121366253534922696257884311200510935235065879363897961779962705662389216377826147573056632586983423882713992616207068793680910077983724311390873986451979029862923042623922530574547189636657423713401485464509554196101679285323935955568353514440258939747859994763405379779766217225584226807299612176710697741613339955579686143075435081213764078639035256537554078242196915996970400333678340227452090349711155779459917124461352066475419189341428088736257387675788409740562250536406344157887820209362494086821824161978986102394752777964150256738037347202748158527093367523716023477650531187014557970643153668594132424368434900802789920702668430084903910363756599079628501490691064316367008144593731568548530211628779032522670367886382979619096455800937723105820682515222238676902784635391124188253631762152041532289466724439753942910926972441839208778921817501632016257300755276768100291213922630999129201734087841675152587592965834124217939880169976309056710997876601843069447416776814782178598035006708088412419247892898547254420525415826920585477293621932423582084752326702851756931928167028060755898393461921807957525207863528551888901392669300011276345926361852734964528747774324677223780297309806846754849875245451904815518637652744317317647143211179316946702984101323197792693319370453275561563153674109569333085510118268009143852508419303995203016796172714761462561153751178053110139101407149189337516043621602056242225508891104246035121597044109013144407226932660470545689899935018179938192266649521130038062596894377990233570313972241039058626259483479066333311375117179961357185079469256729850710651242545168666004755414204645893196392977733294036962772273058096236457569739267991324050360095072032553920669693830239047336263962575079055419435714883360553967858617455262535365061295855782747268822013959896709327907351714429980107097306413266814140331205191969883923862475931450761881716766302877832820545143750008193330950115484342985088112665154222799595737893877802353052984267647837459166055627134349644856267043561338023749106908181941183951619504201973461261177876101385240568659007776001191817009656890163821114606640137783105008236923150691627869140588558156416369745288305690501101776894136434197882749091541758372978037837075573014015818057660651351597851321338602510385962442520768897074434457976588779302194255042599041474665554637662658250077242538025193464479623311764759924577780793138201215031577484982327643607523394825509083470334401841746806340310597987056899579981883712959906425710548951689545052884909283517276438581925315104583847502596296760639795180805353365915958389300386889327844300046381574282782258918525962548077615173125502622529936596550377973847551959630784355577799365761705965982865967424557635345279005118334990830478615653600415374783152507540184645280328524585952161202476890313709273501235817498236571493298749654895386782779179766759135089761593511027424525625528309287751866770635166416350028822719306215714884978656619299126901372415971531639221319343168103979944623136891556803397528203261855249717758122879677928226735893218529728809742882144348829923667112457059543115051033844972134678405007645253711933113018306256088218190902460981305295976871875643370422964619992838432071890057766407807635143708772108303194679973432053561043689573312948035494705666825876977704453236172669335200624636801884665352246317351647264379604979229015008742217397966405961983972633516660333956554094872498162040717077848332039176972547555744557450797982803567928908989519485822501544890227671465600568737139267097742645045832115207472949761308151231409600135975996630704041799234076984444572726820210842150588937311416175925599720591510660262269955372834661194689566491189325277465664736177109359514532269948306057173936100772068208682217639400444495900368032466961320202682036173114743442580353401151672224069382773812677170496553430294515616467184678678792030020822659791908904865201983751295916511577970761338023889093529341487216853711797046032225695987724408840079997305725364574684374109304255966568263690506648609812496868098510961550016545460689396454086122337582821742375104083539757512961363587661921027880040182111964787075969635426571709953409181500763767412103167042426111668256886040082224625723613772189930843237795630696225724213276931936034188497525469280991669805257737731807013088229457870062792263905580925668896198503235357105275819454884495712719773984917547250013659891819179413185745630563853156811258792771397501619754791713582487993233431824120104723413722731048355952532861475911010352236228685431724877057174743012076902261753826784461907609440978352148122373378654363535537527423779159722972710001781489628174156043881530555947591575133409693376160809689625510416080236784694891547545943894700734609322535827525542908211461122577293666648776582645795682043506549563348054261245951008838529050917254122226129826318416180743343274564426202789602954103514327680723592600688919963600888374248961682252440443140188815669972673661576050758135741185845323198411064575674057273867665668873396546122799325797835894558486193737560146465149175773311268519158209589108684086240216081876424324771479346053742624941729704977640642356982324331365691590822080878461084991444512580306511076978937800596130741279585325558636349618127240970158288874216873824951838704552501817893508949665089085251479395947008757551181315330578077495881647071711227664511633209602040849769803584263763252965810992575249319861268641336780035938196972456466791169909982105436054966979564801154456949996576928706374580492185490861144129053669308645339053564645447779740862964322734800502923418546909469401772017086586600267344816212047580441392261659890711019893233319877056937305943721732731557699175198539943610914392432097019863002858603597530508180827784053881487303886611830692443418016947080677333942373760148777011470320107111098384214800324283147683316202234954793494169980995758843501398194232756608641219461116803018641704066532358617789774445106049006048287583451537517485274798923190905177005715443002764524626695916962893326240619655489195033397324034753566702245039997510321151770593110173263918730446926004010420317632659767038070832844002307955739106176629624184553050647068824734670078826015360698746335690762290638032318762068055985498107293703424946601610472901653019360123018138779012421199934779917858705931851636392749178056474978605607372768113527919272168222458216345842947567442927420407200770983984764121029632409456656828731445314400721501323436392995595554816316776788143862512318667637404057443746291089329740198729960956289829495092572803720454527167122521817571180886116414004657008253931711795660320318655818275706933888659970895345437013816318735170244149845475214913177567061992923353721163671652898255175861549774931585441779123549548181660660384393708207143712814189019030946606586370145983167090742311080990332668940009411322108599504197571801912571259592979546841127496457338395069736608396789473046079894471077349928429197051375517672064075431413656337783274682192242552706419596130001924641305929917701037595932868057274700248536877136315612347960278539878240775990715259830544291005

/-- Exceptions to a false-return optimization. These hints never certify a composite. -/
def fallbackValues : List ℕ := [1681, 11461, 7811, 229597, 6313, 2372141, 8321, 18419, 18643, 5671, 23927, 3149, 7181, 13459, 13261, 3569, 42733, 17447, 98149, 216017, 3127, 9263, 1747703, 38279, 13861, 1086571, 5371, 1665803, 12667, 193429, 22201, 12997, 50817757, 5969, 362849, 128329, 5738113, 19549, 33127, 27371, 266393, 13603, 4307, 12877, 440897, 16799, 50429, 13667, 220211, 135689, 129947, 6493, 41527, 159329, 43699, 12449, 18827, 41053, 11183, 3869, 8509, 13199, 22577, 23489, 37523, 48443, 8927, 150079, 17227079, 51353, 9259, 619357, 27023, 56191]

/-- Cheap factors handle common composites; gcd avoids scanning all factors on primes. -/
def hasFactor (F : List ℕ) (v : ℕ) : Bool :=
  (F.take 8).any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) ||
    (let g := Nat.gcd v witnessProduct
     if g = 1 then false
     else if 1 < g ∧ g < v then true
     else if v ∈ F ∧ v ∉ fallbackValues then false
     else F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0))

private theorem any_factor_sound {F : List ℕ} {v : ℕ}
    (h : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨f, _, ⟨hf1, hfv⟩, hmod⟩ := h
  exact ⟨f, hf1, hfv, Nat.dvd_of_mod_eq_zero hmod⟩

theorem hasFactor_sound {F : List ℕ} {v : ℕ} (h : hasFactor F v = true) :
    ∃ f : ℕ, 1 < f ∧ f < v ∧ f ∣ v := by
  unfold hasFactor at h
  rcases Bool.or_eq_true.mp h with hsmall | hlarge
  · exact any_factor_sound hsmall
  · dsimp only at hlarge
    by_cases h1 : Nat.gcd v witnessProduct = 1
    · simp only [if_pos h1, Bool.false_eq_true] at hlarge
    by_cases hg : 1 < Nat.gcd v witnessProduct ∧ Nat.gcd v witnessProduct < v
    · exact ⟨Nat.gcd v witnessProduct, hg.1, hg.2, Nat.gcd_dvd_left v witnessProduct⟩
    by_cases hh : v ∈ F ∧ v ∉ fallbackValues
    · simp only [if_neg h1, if_neg hg, if_pos hh, Bool.false_eq_true] at hlarge
    have hF : F.any (fun f => decide (1 < f) && decide (f < v) && v % f == 0) = true := by
      simpa only [if_neg h1, if_neg hg, if_neg hh] using hlarge
    exact any_factor_sound hF

/-- A candidate `v` is harmless: above the window, known, excluded, or with a proper factor in `F`. -/
def candOk (X Y F : List ℕ) (N' v : ℕ) : Bool :=
  decide (N' ≤ v) || decide (v ∈ X) || decide (v ∈ Y) ||
    hasFactor F v

/-- The window check: for `d` a product of distinct open members of `X` and `5 ^ j` allowed by the ledger, the
only number `2 ^ i * 5 ^ j * d - 1` in `[N, 2 * N)` is harmless. -/
def winOk (X Y F : List ℕ) (N N' : ℕ) : Bool :=
  decide (N' < 2 * N) &&
    (subProds (opens X)).all (fun d => (List.range 3).all (fun j =>
      (5 ^ j * succProd X) % 5 ^ 3 == 0 || decide (N < 5 ^ j * d) ||
        candOk X Y F N' (2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1)))

/-- The weight of `X` alone is already too large. -/
def upOk (X : List ℕ) : Bool := decide (2 * 125 * X.prod ≤ 128 * succProd X)

/-- How many more simple primes `q` can have `5 ∣ q + 1`. -/
def ledgerLeft (X : List ℕ) : ℕ :=
  if (5 ^ 1 * succProd X) % 5 ^ 3 == 0 then 0
  else if (5 ^ 2 * succProd X) % 5 ^ 3 == 0 then 1 else 2

/-- The weight of `X` together with everything that can still come above `N` is too small. -/
def lowOk (X : List ℕ) (N : ℕ) : Bool :=
  decide (5 ≤ N) &&
    decide ((2 ^ 128 + 1) * 128 * succProd X * (N + 1) ^ ((opens X).length + ledgerLeft X + 1) <
      2 * 2 ^ 128 * 125 * X.prod * (N - 1) ^ ((opens X).length + ledgerLeft X) * (N - 3))

-- Section 2. The setting and the state of the search.

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  E : (2 ^ m + 1) * 128 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 125 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  led : ¬ 5 ^ 3 ∣ ∏ p ∈ P, (p + 1)
  hm : 128 ≤ m

/-- The state: the members of `X` are simple primes, those of `Y` are not, and every simple prime below `N` is
in `X`. -/
def St (P : Finset ℕ) (X Y : List ℕ) (N : ℕ) : Prop :=
  (∀ x ∈ X, x ∈ P) ∧ X.Nodup ∧ (∀ y ∈ Y, y ∉ P) ∧ ∀ p ∈ P, p < N → p ∈ X

theorem incl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∈ P) (hyX : y ∉ X) :
    St P (y :: X) Y N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨fun x hx => ?_, List.nodup_cons.mpr ⟨hyX, hXn⟩, hY, fun p hp hpN => List.mem_cons_of_mem _ (hcl p hp hpN)⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hXP x hx

theorem excl {P : Finset ℕ} {X Y : List ℕ} {N y : ℕ} (h : St P X Y N) (hy : y ∉ P) : St P X (y :: Y) N := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, fun x hx => ?_, hcl⟩
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hy
  · exact hY x hx

-- Section 3. Elementary lemmas.

theorem mem_subProds : ∀ (l : List ℕ), (∀ c ∈ l, c.Prime) → ∀ d : ℕ, d ∣ l.prod → d ∈ subProds l
  | [], _, d, hd => by
    rw [List.prod_nil, Nat.dvd_one] at hd
    rw [hd]
    exact List.mem_singleton.mpr rfl
  | c :: t, hl, d, hd => by
    have hc : c.Prime := hl c List.mem_cons_self
    have ht : ∀ x ∈ t, x.Prime := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.prod_cons] at hd
    unfold subProds
    rw [List.mem_append, List.mem_map]
    by_cases hcd : c ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      exact Or.inr ⟨d', mem_subProds t ht d' (Nat.dvd_of_mul_dvd_mul_left hc.pos hd), rfl⟩
    · have hcop : Nat.Coprime d c := ((Nat.Prime.coprime_iff_not_dvd hc).mpr hcd).symm
      rw [mul_comm] at hd
      exact Or.inl (mem_subProds t ht d (Nat.Coprime.dvd_of_dvd_mul_right hcop hd))

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem mem_opens {X : List ℕ} {c : ℕ} (hc : c ∈ X)
    (hopen : ∀ x ∈ X, ¬ c ∣ x + 1) : c ∈ opens X := by
  simp only [opens, List.mem_filter, List.all_eq_true, bne_iff_ne]
  exact ⟨hc, fun x hx => fun he => hopen x hx (Nat.dvd_of_mod_eq_zero he)⟩

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 5 ^ 3 ∣ 5 ^ a * s) : 5 ^ 3 ∣ 5 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 5 hab) s)

/-- The only `2 ^ i * w` in `(N, 2 * N)` is the one given by the binary logarithm of `N / w`. -/
theorem pow_window {N w i t : ℕ} (hw : 0 < w) (hwN : w ≤ N) (ht : t = 2 ^ i * w) (h1 : N < t) (h2 : t < 2 * N) :
    2 ^ (Nat.log2 (N / w) + 1) * w = t := by
  have hq0 : N / w ≠ 0 := Nat.pos_iff_ne_zero.mp (Nat.div_pos hwN hw)
  have hk1 : 2 ^ Nat.log2 (N / w) * w ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.log2_self_le hq0)).trans (Nat.div_mul_le_self _ _)
  have hk2 : N < 2 ^ (Nat.log2 (N / w) + 1) * w := (Nat.div_lt_iff_lt_mul hw).mp Nat.lt_log2_self
  have hgt : Nat.log2 (N / w) < i := by
    by_contra hle
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hle))
    omega
  have hlt : i < Nat.log2 (N / w) + 2 := by
    by_contra hge
    have h3 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge))
    have e : 2 ^ (Nat.log2 (N / w) + 2) * w = 2 * (2 ^ (Nat.log2 (N / w) + 1) * w) := by ring
    omega
  have hi : i = Nat.log2 (N / w) + 1 := by omega
  rw [ht, hi]

-- Section 4. The window lemma: the closure of the known set moves from `N` to `N'`.

theorem extend {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y F : List ℕ} {N N' : ℕ}
    (h : St P X Y N) (hchk : winOk X Y F N N' = true) : St P X Y N' := by
  obtain ⟨hXP, hXn, hY, hcl⟩ := h
  refine ⟨hXP, hXn, hY, fun p hp hpN' => ?_⟩
  by_cases hpN : p < N
  · exact hcl p hp hpN
  by_contra hpX
  simp only [winOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hchk
  obtain ⟨hN2, hall⟩ := hchk
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 5 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 5 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 5 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hpX ((C.s3 c hc hc2 hcz p hp x (hXP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (opens X).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => List.dvd_prod (hopen c hc hcd))
  have hmem : d ∈ subProds (opens X) := mem_subProds _
    (fun c hc => (C.hP c (hXP c (List.mem_filter.mp hc).1)).1) d hdD
  have hjdvd : 5 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 3 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 5 (by omega : 3 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hw0 : 0 < 5 ^ j * d := Nat.pos_of_ne_zero (by rw [← hjd]; exact hu0)
  have hpw : p + 1 = 2 ^ i * (5 ^ j * d) := by rw [hiu, hjd]
  have hwN : 5 ^ j * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (5 ^ j * d) ≤ 2 ^ i * (5 ^ j * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have h1 := hall d hmem j (List.mem_range.mpr hjL)
  rw [Bool.or_eq_true, Bool.or_eq_true] at h1
  rcases h1 with (h1 | h1) | h1
  · have h2 : 5 ^ 3 ∣ 5 ^ j * succProd X := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1)
    have h3 : 5 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd hXP hXn (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  · exact absurd (of_decide_eq_true h1) (not_lt.mpr hwN)
  · have hv : 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1 = p := by
      rw [pow_window hw0 hwN hpw (by omega) (by omega), Nat.add_sub_cancel]
    rw [hv] at h1
    simp only [candOk, Bool.or_eq_true, decide_eq_true_eq] at h1
    rcases h1 with ((h1 | h1) | h1) | h1
    · omega
    · exact hpX h1
    · exact hY p h1 hp
    · obtain ⟨f, hf1, hfp, hfd⟩ := hasFactor_sound h1
      rcases (Nat.dvd_prime hpp).mp hfd with h | h <;> omega

-- Section 5. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : upOk X = true) : False := by
  obtain ⟨hXP, hXn, -, -⟩ := h
  simp only [upOk, decide_eq_true_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 125 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 128 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 125 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 125 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (128 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (128 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 128 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (128 / 125) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 128 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 125 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp [ne_of_gt this]
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp [h2.ne', hY.ne']
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 128 + 1) * 128 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 128 * 125 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 128) * (128 / 125) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 128) * (128 / 125) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 128 + 1) * 128 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 128 * 125 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx P m) {X Y : List ℕ} {N : ℕ}
    (h : St P X Y N) (hchk : lowOk X N = true) : False := by
  obtain ⟨hXP, hXn, -, hcl⟩ := h
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({5} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({5} : Finset ℕ) → c ≠ 5 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 5 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ opens X := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    refine mem_opens hcX fun x hx hcx => ?_
    exact hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ (opens X).length := by
    refine (Finset.card_le_card_of_injOn g (t := (opens X).toFinset) ?_ ?_).trans (List.toFinset_card_le _)
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 5 ^ 3 ∣ 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 5 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤ ledgerLeft X := by
    unfold ledgerLeft
    by_contra hlt
    apply hledB
    split_ifs at hlt with h1 h2
    · exact pow_mul_dvd (by omega : 1 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h1))
    · exact pow_mul_dvd (by omega : 2 ≤ _) (Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp h2))
    · exact pow_mul_dvd (by omega : 3 ≤ _) (Dvd.intro _ rfl)
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 5 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 5 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm128 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 128 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (128 / 125) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 128) * (128 / 125) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) * (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (128 / 125) ≤ (1 + 1 / (2 : ℚ) ^ 128) * (128 / 125) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) * ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (128 / 125) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 128) * (128 / 125) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((opens X).length + ledgerLeft X) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith


/-- Proper-divisor witnesses, in frequency order. -/
set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
def factors : List ℕ := [3, 5, 7, 11, 13, 17, 31, 19, 29, 47, 23, 233, 41, 9241, 37, 71, 59, 43, 61, 113, 83, 67, 53, 73, 761, 367, 79, 223, 211, 137, 181, 397, 173, 89, 97, 127, 131, 1531, 1447, 1381, 163, 157, 103, 109, 151, 101, 33601, 1361, 21407, 139, 107, 3461, 8941, 167, 149, 191, 1051, 1681, 317, 263, 353, 257, 643, 2593, 1129, 577, 1483, 331, 347, 5197, 13367, 241, 283, 887, 251, 277, 7247, 431, 421, 271, 479, 523, 467, 1879, 33773, 641, 199, 227, 3673, 193, 313, 3391, 839, 379, 269, 20897, 8429, 229, 293, 547, 677, 1873, 2239, 857, 419, 197, 4987, 557, 373, 239, 179, 457, 401, 587, 3079, 569, 3163, 337, 821, 2131, 613, 647, 487, 1511, 62869, 11461, 863, 383, 563, 7811, 883, 743, 541, 389, 2969, 307, 1259, 25097, 311, 3931, 769, 349, 6091, 661, 4271, 2063, 619, 599, 1307, 6113, 6079, 439, 3089, 4483, 1487, 509, 1171, 2719, 709, 461, 1289, 1789, 7477, 1217, 1033, 593, 17989, 1951, 1523, 941, 281, 1321, 2693, 2017, 1571, 50047, 7151, 6803, 449, 683, 2351, 409, 2113, 1553, 1249, 1429, 229597, 701, 829, 4021, 739, 3217, 26597, 443, 57773, 28591, 1291, 7349, 673, 1163, 3701, 3389, 1087, 16141, 1013, 1009, 3343, 28627, 773, 1987, 6661, 3137, 631, 359, 2267, 18583, 105319, 1103, 607, 19571, 6313, 3229, 50647, 601, 571, 1583, 3019, 10159, 503, 971, 997, 463, 3257, 1187, 1117, 2347, 2372141, 80909, 14639, 983, 1559, 1439, 12437, 809, 12619, 3623, 15581, 1283, 13411, 2683, 300787, 8321, 491, 1061, 21841, 6637, 1201, 2503, 1193, 100999, 499, 877, 2371, 653, 7283, 36709, 659, 2617, 11909, 2089, 18419, 1861, 4421, 1549, 3947, 3671, 3499, 36877, 3767, 2531, 719, 3041, 5261, 3067, 14867, 1699, 18671, 3169, 19927, 853, 18643, 5009, 1367, 7691, 3529, 947, 10639, 26489, 1237, 15601, 1303, 68699, 2917, 1753, 2269, 14591, 2383, 5671, 919, 1319, 1499, 23927, 7559, 1609, 1489, 1021, 8641, 4519, 1759, 55381, 1213, 182803, 1493, 17903, 1181, 66089, 3541, 16927, 433, 787, 1567, 1297, 5779, 3149, 7823, 823, 3121, 3467, 617, 7369, 11807, 7517, 31391, 28571, 4889, 31013, 10079, 6427, 6421, 1123, 2767, 10259, 2579, 7181, 11003, 1637, 73939, 10939, 1451, 3907, 16381, 1031, 1301, 2341, 76387, 38747, 1109, 18517, 129893, 198571, 3109, 9013, 6581, 3919, 11617, 40763, 1019, 26627, 521, 36979, 1453, 229469, 6043, 2333, 12703, 4733, 15451, 1327, 1723, 25463, 3539, 27823, 937, 2141, 4957, 565109, 5059, 40231, 96757, 14387, 13459, 8039, 991, 3709, 1597, 1373, 757, 2473, 5741, 3847, 3877, 1039, 68521, 751, 6199, 4523, 2887, 1811, 7213, 2557, 81071, 54979, 18719, 2803, 797, 8537, 10691, 22697, 127033, 20333, 13261, 145007, 3313, 188311, 827, 2053, 138893, 8677, 907, 13859, 54101, 811, 1663, 1867, 3557, 14447, 9497, 2153, 3569, 47857, 4507, 25453, 7333, 83857, 7229, 1093, 15149, 33479, 43867, 3571, 42733, 2213, 12037, 2003, 1409, 2011, 2137, 17447, 2399, 5881, 9007, 4789, 11251, 2099, 77863, 953, 4597, 7949, 14813, 4871, 3583, 3299, 1619, 3911, 5563, 38833, 1741, 2837, 69383, 5669, 2377, 98149, 22961, 19889, 1433, 1231, 7883, 74887, 216017, 4129, 24917, 3697, 7237, 691, 3617, 25037, 9851, 7607, 3127, 8713, 9263, 13613, 28031, 4261, 3359, 2039, 15661, 6323, 42197, 859, 26497, 245899, 1471, 76831, 33857, 3271, 3863, 2927, 24379, 20693, 1747703, 21503, 2203, 7529, 1667, 117731, 6361, 3797, 36923, 41491, 1399, 3779, 34123, 6781, 3049, 13963, 17737, 2671, 1049, 2293, 733, 9043, 6673, 2851, 5333, 3623821, 11399, 4447, 8243, 15271, 161237, 30559, 2389, 5309, 56821, 3187, 89519, 1801, 150889, 6709, 1913, 2069, 12923, 14843, 5501, 6469, 28439, 41669, 14543, 5519, 1607, 4603, 4951, 21089, 9689, 42853, 2081, 14983, 2711, 6703, 25801, 1097, 2207, 88747, 29311, 27107, 1151, 22877, 11057, 7759, 4211, 67559, 5351, 911, 26683, 642701, 41221, 49991, 24023, 5737, 8081, 10891, 44753, 13757, 3457, 32779, 15797, 25469, 1069, 58549, 14951, 188159, 18803, 1823, 929, 2129, 2777, 38279, 13711, 19759, 91807, 2447, 11863, 1423, 29387, 13861, 80683, 4999, 24109, 8731, 1063, 977, 6691, 15527, 34919, 6577, 16481, 1481, 4157, 4919, 2801, 4423, 3181, 5879, 49103, 3691, 5647, 8647, 5527, 4327, 6121, 5903, 6607, 4651, 2273, 4111, 24337, 1223, 9137, 56671, 12539, 8093, 3251, 27689, 1949, 22453, 3469, 3559, 9343, 27449, 20297, 9371, 51803, 15101, 4787, 2243, 17183, 6871, 171427, 9547, 6337, 25999, 1086571, 8353, 24019, 1721, 18301, 4159, 6551, 3011, 881, 2339, 136973, 3637, 54011, 81953, 6131, 14411, 7867, 290141, 6277, 7829, 3719, 4363, 8089, 4463, 7583, 8123, 1697, 3917, 6883, 3769, 110023, 23081, 12671, 14071, 29501, 57709, 28069, 11969, 28961, 22441, 2207017, 7561, 229153, 42643, 10099, 2963, 11959, 2609, 514061, 16417, 18049, 5371, 41023, 22669, 50599, 2731, 3433, 53173, 330887, 90373, 2437, 44257, 1979, 686149, 193373, 27509, 18353, 2659, 5701, 6529, 3989, 7817, 5927, 6373, 13337, 171923, 727, 246017, 4547, 2819, 20771, 12457, 2521, 1543, 35747, 1153, 9041, 11597, 4937, 6827, 1650137, 71081, 3259, 2843, 2749, 77291, 82219, 36637, 18041, 2381, 8627, 33797, 27191, 9293, 5849, 5399, 2543, 1933, 14621, 17207, 59011, 5419, 4729, 8963, 38611, 213881, 20479, 42461, 9059, 2689, 23357, 9697, 10837, 2393, 17491, 5153, 23159, 1277, 2551, 3463, 26561, 138071, 39779, 155777, 5147, 11213, 12409, 814747, 10289, 73523, 1997, 53881, 16553, 33391, 17257, 14633, 1665803, 62299, 1831, 33151, 11783, 5717, 11393, 12667, 789377, 109159, 4861, 16661, 1877, 2909, 4723, 3733, 2027, 3547, 91433, 4831, 2423, 7457, 59149, 4001, 4451, 67931, 36887, 35923, 61007, 4297, 11549, 28597, 24169, 14723, 2539, 9283, 5479, 4409, 40759, 1051819, 14533, 8609, 7411, 5821, 18199, 75511, 66499, 5939, 3631, 77191, 1747, 406037, 48473, 191071, 24317, 7841, 6007, 7417, 2297, 3373, 193429, 12757, 45757, 3833, 967, 2477, 632447, 84047, 14923, 3347, 32261, 6343, 236293, 1279, 9199, 2617067, 210437, 7019, 9551, 5323, 91771, 13380113, 4373, 169019, 8297, 151391, 7879, 43403, 5651, 2971, 1787, 3209, 129499, 303469, 102061, 9277, 44917, 2663, 41809, 2198003, 39317, 22201, 60943, 9629, 33629, 5987, 2789, 31193, 15217, 3593, 13729, 19267, 72859, 11351, 15619, 5407, 2143, 9857, 37607, 2111, 1229, 5171, 1459, 4093, 6101, 13451, 6229, 1889, 36643, 5783, 252481, 1837867, 2309, 6163, 26399, 12997, 572879, 11827, 6659, 4813, 20743, 15473, 16369, 194309, 23827, 40177, 9803, 2699, 53897, 1733, 29531, 62591, 4633021, 25609, 75641, 3253, 55823, 316321, 2957, 3307, 143609, 4339, 6481, 18617, 3821, 5653, 4253, 86599, 3851, 12829, 1709, 25219, 27617, 768983, 5209, 1669, 2791, 32141, 65269, 30097, 9377, 29207, 185737, 45119, 50817757, 6367, 34607, 97987, 82237, 3761, 28541, 1657, 5557, 3491, 7789, 5969, 3803, 9067, 362849, 50053, 11579, 38303, 128329, 140761, 5738113, 64891, 9931, 8377, 47387, 8923, 19301, 3323, 12601, 8539, 19549, 2281, 7963, 29741, 10399, 13913, 44497, 20929, 4618253, 2879, 13691, 13799, 308801, 3823, 33127, 115637, 23053, 1847, 3967, 109819, 10597, 48341, 11083, 69677, 230683, 2027713, 16253, 28447, 55511, 66697, 90931, 1783, 40993, 61949, 14303, 3221, 12149, 361223, 79847, 34039, 758617, 3923, 199931, 47497, 6863, 3607, 7297, 6899, 7043, 8831, 13249, 41299, 13309, 7129, 55889, 16763, 217849, 41513, 732761, 14887, 13159, 670261, 3793, 620663, 19009, 12289, 78437, 58099, 1091, 14327, 4973, 46747, 2311, 27371, 6389, 1613, 37357, 49823, 7127, 2999, 8779, 4649, 671557, 2251, 49927, 577007, 99251, 3361, 22727, 4703, 279047, 12239, 98893, 4931, 24977, 4759, 19961, 25391, 77201, 11161, 26111, 682789, 16127, 124171, 64327, 14347, 47521, 11927, 9769, 9323, 41651, 21599, 6397, 1922471, 367357, 6221, 71719, 6197, 13297, 31643, 8807, 266393, 43789, 14489, 33721, 24767, 15767, 68389, 4643, 64901, 6761, 15331, 180773, 4231, 46181, 20963, 2256739, 12143, 344653, 693437, 17321, 23399, 21283, 3167, 13603, 4969, 139921, 5743, 6217, 72461, 6449, 12373, 4027, 2833, 90989, 150979, 12043, 5861, 195731, 145177, 5851, 60397, 9479, 213589, 61843, 149531, 14221, 5623, 122971, 13001, 18917, 2633, 50593, 16061, 18913, 128431, 5099, 1777, 2459, 5807, 214987, 19427, 59447, 2861, 6857, 40709, 29251, 4229, 5387, 9883, 14009, 26227, 34687, 88937, 13063, 21379, 61333, 38047, 20219, 409897, 15131, 33809, 62903, 78713, 36691, 56081, 12487, 10993, 5003, 6977, 20183, 1407611, 5749, 17191, 191089, 7669, 31541, 50129, 164531, 55793, 9049, 23609, 15809, 10781, 8699, 11489, 10859, 17077, 13049, 54751, 100361, 4307, 5689, 4243, 13469, 20873, 11701, 14149, 6983, 13997, 19469, 14557, 4051, 389911, 292577, 21179, 19843, 128153, 114769, 217859, 13291, 117193, 83609, 5693, 75781, 24821, 1901, 5101, 36913, 187361, 1621, 3449, 25693, 97771, 27803, 3677, 49739, 10889, 60607, 2075179, 2093407, 12877, 13327, 39631, 440897, 41687, 25703, 37663, 16249, 6211, 10601, 6763, 29581, 30869, 91867, 15731, 75997, 35437, 20441, 15377, 13633, 38791, 40949, 1693, 51827, 5297, 67939, 14767, 136739, 16747, 4073, 2237, 631361, 227537, 3061, 130369, 11113, 21433, 31147, 8933, 218599, 2687, 816691, 4943, 472541, 16799, 50423, 50429, 3371, 6619, 3853, 12781, 4049, 14057, 2677, 52021, 74353, 88261, 18013, 9887, 4457, 88867, 180361, 219647, 5923, 3643, 313289, 6599, 4127, 20939, 4591, 101533, 5471, 36473, 1279661, 51197, 43037, 27791, 8117, 12967, 157667, 8159477, 264487, 7207, 13667, 132667, 184649, 3533, 1482541, 181787, 8803, 5449, 10531, 18587, 36131, 7699, 908603, 26557, 123941, 20107, 64811, 6287, 559201, 5503, 23531, 7523, 1700269, 5393, 38861, 20233, 544171, 1027003, 8161, 29669, 16451, 168943, 3020911, 180751, 3739, 360509, 3546451, 23629, 1973, 342197, 1977139, 12944389, 7877, 8011, 34883, 8527, 4219, 301753, 220211, 103001, 4663, 35279, 11839, 5683, 5507, 3037, 26723, 14083, 1435339, 8581, 4162187, 8761, 2287, 78779, 13679, 186877, 37199, 66037, 11681, 36469, 90437, 3943, 1188667, 44089, 56659, 37567, 24029, 4337, 7577, 500777, 61991, 2857, 142469, 9181, 43661, 13183, 148249, 19381, 67141, 154619, 10333, 12823, 390097, 9967, 2441, 3023, 392131, 271177, 21227, 8389, 21323, 16103, 8951, 21929, 15053, 36319, 53693, 139123, 157951, 94847, 155377, 9721, 41243, 4273, 712669, 193451, 378179, 1407151, 2647, 1931, 14897, 109537, 22343, 113089, 267727, 45587, 4882061, 192883, 43133, 35797, 12647, 43451, 135029, 71713, 5641, 5581, 8597, 19069, 17851, 239849, 29567, 5437, 398213, 15329, 42293, 8753, 96043, 6073, 19583, 4909, 1788229, 51263, 31139, 24793, 73673, 4217, 14561, 190753, 4903, 7121, 104347, 5023, 13627, 135689, 19013, 52301, 129947, 54493, 4177, 213119, 24889, 7297253, 59107, 295439, 6493, 23789, 543637, 939901, 3119, 138323, 18947, 22859, 77839, 1427, 295313, 88993, 64927, 9227, 5867, 3527, 215143, 346873, 9901, 5189, 1393027, 4099, 29753, 95723, 5897, 6379, 2621, 36187, 113777, 98041, 59443, 5801, 60449, 39761, 85087, 347287, 104479, 2741, 120811, 168533, 2526869, 13127, 27631, 542071, 99371, 3203, 12743, 7591, 4783, 41527, 28867, 208049, 118253, 10369, 9677, 55987, 6329, 125743, 7109, 63473, 45893, 19259, 9829, 159329, 22159, 9511, 7589, 2729, 1076443, 32323, 3511, 126839, 33181, 13003, 560929, 7673, 26321, 33658307, 175891, 1601, 12919, 584849, 27409, 19727, 35251, 2221, 58073, 48527, 66821, 195781, 9439, 129457, 2581919, 12049, 935819, 112807, 44267, 12497, 43049, 49939, 150523, 204143, 659047, 11239, 43699, 16033, 3881, 20063, 306239, 338777, 14851, 289643, 9431, 4799, 45779, 16069, 12449, 14717, 6947, 18869, 35419, 99497, 124513, 429281, 165611, 109229, 558611, 73553, 2953, 6353, 18827, 600451, 39103, 16333, 41053, 34261, 18289, 193751, 4691, 22303, 8887, 50459, 11183, 13697, 161783, 201833, 10133, 4007, 23581, 151273, 10313, 1304137, 16493, 1817177, 73727, 2591, 2145713, 122131, 89273, 12263, 45673, 30133, 8693, 5981, 32713, 28211, 10343, 8009, 43973, 78203, 470161, 136711, 92641, 20719, 2903, 19801, 5839, 30181, 35603, 782501, 1407473, 46457, 36017, 691433, 594571, 18679, 728477, 98411, 19709, 147551, 83719, 349303, 508943, 6793, 22367, 6733, 14821, 26431, 29867, 3869, 11987, 5021, 16987, 62563, 4201, 7393, 4079, 8509, 2083, 2357, 15359, 1299223, 2378399, 296921, 8513, 5452933, 12893, 5843, 71387, 76579, 231809, 293599, 37691, 13199, 2209853, 23279, 556289, 9078109, 2774929, 22577, 20809, 174071, 10789, 48121, 98057, 231607, 499507, 4877, 442781, 54941, 23603, 23873, 23489, 47161, 34469, 4993, 89563, 107101, 28387, 783023, 32183, 6991, 28559, 342347, 260413, 6653, 1907377, 2029, 16361, 8419, 54181, 357611, 52081, 4517, 103651, 33353, 1036163, 30829, 259099, 4153, 67213, 94543, 408803, 22573, 41539, 10141, 29023, 71293, 61651, 116741, 838837, 338197, 5149013, 3319, 220861, 196073, 48857, 609709, 6689, 7873, 1356877, 511457, 4779563, 16787, 1026917, 81293, 479951, 9349, 17027, 318023, 195511, 2467, 187711, 28229, 36973, 10247, 17477, 25939, 5531, 61757, 14929, 5011, 1859173, 20411, 5857, 4561, 34183, 42013, 6571, 98963, 39341, 201911, 103951, 40699, 5069761, 1937071, 8147, 37523, 209179, 27583, 4793, 60427, 455219, 1742249, 18211, 4432861, 3265051, 155371, 29879, 5984917, 22129, 3385139, 30497, 283837, 372149, 7219, 684637, 16759, 124471, 162973, 1129741, 21598657, 11353, 3329, 19940117, 25439, 3792731, 4493, 34963, 37313, 10181, 13841, 28513, 32353, 3028799, 77041, 20341, 39671, 28603, 7027, 5303, 2472227, 28279, 11923, 140837, 11939, 29021, 101627, 13901, 552283, 22409, 8293, 5657, 8317, 8563, 12227, 3157277, 5281, 260207, 110647, 15161, 2279261, 575837, 7211, 57193, 270451, 588509, 70841, 13709, 58679, 2713, 9739, 104761, 2427961, 25111, 18439, 22741, 48443, 333911, 44701, 7575371, 89491, 360391, 11311, 8927, 64717, 25301, 1352209, 8059, 15973, 29033, 150079, 24077, 1579, 26993, 77153, 20483, 231019, 215447, 2161, 3511427, 131303, 149111, 9433, 1297523, 358637, 1701881, 228131, 185599, 25579, 4549, 9127, 278623, 20144549, 12377, 34729, 32839, 41507, 22921, 74297, 31567, 34019, 13313, 61717, 11299, 30389, 26951, 11491, 23879, 10667, 10477, 273047, 17569, 719599, 985921, 52757, 7103, 41659, 32059, 117353, 390211, 4133, 94063, 17227079, 27241, 28771, 15971, 11467, 9839, 12253, 531581, 2707, 421559, 18143, 25121, 107641, 38993, 4019, 825389, 6917, 9473, 70457, 47279, 82657, 128717, 12953, 18461, 10069, 43177, 13789, 12101, 5119, 9151, 6301, 15959, 23339, 4801, 9613, 57781, 81869, 265021, 165229, 6869, 27539, 5827, 29209, 90679, 97511, 33457, 10103, 7547, 264553, 51353, 13187, 17957, 19853, 29921, 83207, 4777819, 41351, 193841, 2411, 10267, 771289, 22993, 21121, 15017, 22259, 34297, 29959, 363523, 30029, 148933, 8167, 22811, 38039, 100411, 13907, 55667, 4449617, 177761, 243077, 160087, 10937, 9259, 6247, 61981, 192043, 828917, 680539, 8053, 490559, 228521, 3792161, 5507969, 101111, 2753, 8329, 192347, 221891, 39371, 121577, 46021, 19319, 12979, 31817, 48751, 24611, 165479, 9791, 23549, 28409, 55103, 89237, 1396979, 44711, 108791, 20509, 167423, 276011, 27138301, 17489, 97423, 189199, 48299, 548423, 9817, 42318583, 124427, 6701, 173599, 106397, 25793, 73453, 1402309, 74189, 141719, 13339, 8447, 71699, 9643, 25373, 83497, 264949, 147709, 25673, 42793, 40127, 205463, 95189, 202231, 487997, 14669, 72251, 2939, 631151, 628363, 26737, 36191, 221209, 259631, 7177, 43969, 312353, 376811, 2140349, 29629, 252313, 464279, 10457, 30577, 100483, 1627, 32423, 139187, 9157, 7796561, 18793, 5273, 31153, 11551, 1871, 7017233, 14449, 2549, 73951, 135571, 162389, 4469609, 28477, 8479057, 812477, 19694251, 21943, 23677, 185077, 89393, 162413, 4971971, 619357, 24203, 2311333, 458449, 39451, 276371, 6060781, 13553, 191297, 161771, 14321, 7727, 10853, 72091, 169639, 1160429, 38299, 27023, 87553, 54193, 20269, 25169, 135427, 1230949, 39241, 152839, 4385323, 13229, 8191, 47297, 7927, 2126149, 20981, 569263, 8501, 232091, 11027, 24841, 255361, 93997, 6053, 56191, 17387, 264133, 2797, 82141, 1387691, 19163, 5400071, 12653, 522623, 11071, 229939, 13103, 72421, 291103, 85303, 27481, 13147, 5521, 99721, 11069, 10861, 5639, 64483, 496079, 20147, 11587, 31883, 118213, 84673, 90841, 4933, 1337057, 26759, 6037, 26731, 529649, 162839, 8431, 46877]

/-- The least candidate not already certified harmless, capped by the window. -/
def advance (X Y : List ℕ) (N : ℕ) : ℕ :=
  let S := succProd X
  (subProds (opens X)).foldl (fun b d =>
    (List.range 3).foldl (fun b j =>
      if (5 ^ j * S) % 5 ^ 3 == 0 || decide (N < 5 ^ j * d) then b
      else
        let v := 2 ^ (Nat.log2 (N / (5 ^ j * d)) + 1) * (5 ^ j * d) - 1
        if candOk X Y factors b v then b else v) b) (2 * N - 1)

/-- Bounded exhaustive search; every accepting leaf is an exact contradiction. -/
def search : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, _, _ => false
  | fuel + 1, X, Y, N =>
      if upOk X = true then true
      else if lowOk X N = true then true
      else
        let N' := advance X Y N
        if N < N' then winOk X Y factors N N' && search fuel X Y N'
        else decide (N ∉ X) && search fuel (N :: X) Y N && search fuel X (N :: Y) N

theorem search_sound {m : ℕ} {P : Finset ℕ} (C : Ctx P m) :
    ∀ (fuel : ℕ) (X Y : List ℕ) (N : ℕ),
      search fuel X Y N = true → St P X Y N → False
  | 0, _, _, _, h, _ => by simp [search] at h
  | fuel + 1, X, Y, N, h, hs => by
      by_cases hu : upOk X = true
      · exact up_kill C hs hu
      by_cases hl : lowOk X N = true
      · exact low_kill C hs hl
      by_cases hw : N < advance X Y N
      · have hh : winOk X Y factors N (advance X Y N) = true ∧
            search fuel X Y (advance X Y N) = true := by
          simpa only [search, if_neg hu, if_neg hl, if_pos hw, Bool.and_eq_true] using h
        exact search_sound C fuel X Y (advance X Y N) hh.2 (extend C hs hh.1)
      · have hh : (N ∉ X ∧ search fuel (N :: X) Y N = true) ∧
            search fuel X (N :: Y) N = true := by
          simpa only [search, if_neg hu, if_neg hl, if_neg hw, Bool.and_eq_true,
            decide_eq_true_eq] using h
        by_cases hy : N ∈ P
        · exact search_sound C fuel (N :: X) Y N hh.1.2 (incl hs hy hh.1.1)
        · exact search_sound C fuel X (N :: Y) N hh.2 (excl hs hy)

set_option maxHeartbeats 0 in
set_option maxRecDepth 1000000 in
private theorem search_checked : search 256 [] [5, 79, 157, 313] 3 = true := by decide +kernel

/-- Complete finite search with no remaining arithmetic branch. -/
theorem forest_contradiction {m : ℕ} {P : Finset ℕ} (C : Ctx P m)
    (hExcluded : ∀ y ∈ ([5, 79, 157, 313] : List ℕ), y ∉ P) : False := by
  apply search_sound C 256 [] [5, 79, 157, 313] 3 search_checked
  refine ⟨by simp, by simp, hExcluded, ?_⟩
  intro p hp hp3
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)

end Erdos1052Wall3Certificate

/-!
Unchecked cancellation/context wrapper for sole repeated odd prime 5^4 and
a = 2 modulo 4. Separate from the submitted Wall18 proof.
The fixed prime chain and the binary seed consume two factors of 5, leaving
successor budget two.
-/

namespace Erdos1052W3Cancellation

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts prime_dvd_prime_pow one_add_pow_dvd_of_odd_mul)

def fixedPrimes : Finset ℕ := {79, 157, 313}

theorem fixed_forced {a : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) :
    fixedPrimes ⊆ P := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 625 → c ∈ ({5} : Finset ℕ) := by
    simpa using (prime_dvd_prime_pow (e := 4) (by norm_num : Nat.Prime 5))
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  have hseed : 5 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2) ha
    norm_num at hd
    simpa [add_comm] using hd
  have h313 : 313 ∈ P := S7 313 (by norm_num) (by norm_num) (by simp) (by norm_num)
  have h157 : 157 ∈ P := S1 157 (by norm_num) (by norm_num) (by simp) 313 h313 (by norm_num)
  have h79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (by simp) 157 h157 (by norm_num)
  simp [fixedPrimes, Finset.insert_subset_iff, h79, h157, h313]

theorem fixed_cancel {a : ℕ} {P : Finset ℕ}
    (hW : fixedPrimes ⊆ P)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) :
    (2 ^ a + 1) * 64 * ∏ p ∈ P \ fixedPrimes, (p + 1) =
      2 ^ a * 125 * ∏ p ∈ P \ fixedPrimes, p := by
  rw [← Finset.prod_sdiff (f := fun p : ℕ => p + 1) hW,
    ← Finset.prod_sdiff (f := fun p : ℕ => p) hW] at E
  have hnum : (∏ p ∈ fixedPrimes, (p + 1)) = 3968960 := by decide
  have hden : (∏ p ∈ fixedPrimes, p) = 3882139 := by decide
  rw [hnum, hden, pow_succ] at E
  nlinarith only [E]

theorem residual_normalize {a : ℕ} {Q : Finset ℕ}
    (ha : a % 4 = 2) (ha6 : 6 ≤ a)
    (E : (2 ^ a + 1) * 64 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 125 * ∏ q ∈ Q, q) :
    ∃ d t : ℕ, a = 6 + d ∧ 2 ^ a + 1 = 5 * t ∧
      t * ∏ q ∈ Q, (q + 1) = (2 ^ d * 25) * ∏ q ∈ Q, q := by
  obtain ⟨d, had⟩ := Nat.exists_eq_add_of_le ha6
  have hseed : 5 ∣ 2 ^ a + 1 := by
    have hd := one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 2) ha
    norm_num at hd
    simpa [add_comm] using hd
  obtain ⟨t, ht⟩ := hseed
  refine ⟨d, t, had, ht, ?_⟩
  rw [ht, had, pow_add] at E
  norm_num only [show (2 : ℕ) ^ 6 = 64 by norm_num] at E
  nlinarith only [E]

theorem residual_facts {a : ℕ} {Q : Finset ℕ}
    (ha : a % 4 = 2) (ha6 : 6 ≤ a)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (h5 : 5 ∉ Q)
    (E : (2 ^ a + 1) * 64 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 125 * ∏ q ∈ Q, q) :
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 →
      ∀ p ∈ Q, c ∣ p + 1 → c ∈ Q) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 →
      ∀ p ∈ Q, ∀ p' ∈ Q, c ∣ p + 1 → c ∣ p' + 1 → p = p') ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 5 →
      ∀ p ∈ Q, ¬ c * c ∣ p + 1) ∧
    (¬ 5 ^ 3 ∣ ∏ p ∈ Q, (p + 1)) := by
  obtain ⟨d, t, had, ht, Et⟩ := residual_normalize ha ha6 E
  have hK : ∀ c : ℕ, c.Prime → c ∣ 2 ^ d * 25 → c ∈ ({2, 5} : Finset ℕ) := by
    intro c hc hd
    rcases hc.dvd_mul.mp hd with h2 | h5
    · have hc2 : c = 2 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow h2)
      simp [hc2]
    · have hc5 : c = 5 := (Nat.prime_dvd_prime_iff_eq hc (by norm_num)).mp
        (hc.dvd_of_dvd_pow (show c ∣ 5 ^ 2 by simpa using h5))
      simp [hc5]
  have E0 : (2 ^ 0 + 1) * t * ∏ q ∈ Q, (q + 1) =
      2 ^ (0 + 1) * (2 ^ d * 25) * ∏ q ∈ Q, q := by
    norm_num
    nlinarith only [Et]
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hQ hK E0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc hc2 hc5 p hp hd
    exact S1 c hc hc2 (by simp [hc2, hc5]) p hp hd
  · intro c hc hc2 hc5 p hp p' hp' hd hd'
    exact S3 c hc hc2 (by simp [hc2, hc5]) p hp p' hp' hd hd'
  · intro c hc hc2 hc5 p hp
    exact S6 c hc hc2 (by simp [hc2, hc5]) p hp
  · intro hd
    have hh : 5 ^ 3 ∣ t * ∏ p ∈ Q, (p + 1) := hd.mul_left t
    rw [Et] at hh
    have h5rhs : 5 ∣ 2 ^ d * ∏ p ∈ Q, p := by
      have hh' : 5 ^ 2 * 5 ∣ 5 ^ 2 * (2 ^ d * ∏ p ∈ Q, p) := by
        convert hh using 1 <;> ring
      exact (Nat.mul_dvd_mul_iff_left (by norm_num : 0 < 5 ^ 2)).mp hh'
    rcases (Nat.Prime.dvd_mul (by norm_num : Nat.Prime 5)).mp h5rhs with h52 | h5prod
    · have := (Nat.Prime.dvd_of_dvd_pow (by norm_num) h52)
      omega
    · obtain ⟨q, hqQ, h5q⟩ :=
        (Prime.dvd_finsetProd_iff (by norm_num : Nat.Prime 5).prime _).mp h5prod
      have hqeq : 5 = q :=
        (Nat.prime_dvd_prime_iff_eq (by norm_num) (hQ q hqQ).1).mp h5q
      subst q
      exact h5 hqQ

theorem residual_excluded {P : Finset ℕ} (h5 : 5 ∉ P) :
    ∀ y ∈ ([5, 79, 157, 313] : List ℕ), y ∉ P \ fixedPrimes := by
  intro y hy hmem
  obtain ⟨hyP, hyW⟩ := Finset.mem_sdiff.mp hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact h5 hyP
  all_goals exact hyW (by simp [fixedPrimes])

/-- Context wrapper for the complete finite certificate. Concatenate this file
after Wall3CertificateUnchecked.lean for checking. -/
theorem excluded_branch {a : ℕ} {P : Finset ℕ}
    (ha : a % 4 = 2) (hm : 128 ≤ a)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * 626 * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 625 * ∏ p ∈ P, p) : False := by
  have hW := fixed_forced ha hP E
  let Q := P \ fixedPrimes
  have hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 :=
    fun q hq => hP q (Finset.mem_sdiff.mp hq).1
  have h5Q : 5 ∉ Q := fun hq => h5 (Finset.mem_sdiff.mp hq).1
  have EQ : (2 ^ a + 1) * 64 * ∏ q ∈ Q, (q + 1) =
      2 ^ a * 125 * ∏ q ∈ Q, q := fixed_cancel hW E
  obtain ⟨s1, s3, s6, led⟩ := residual_facts ha (by omega : 6 ≤ a) hQ h5Q EQ
  have E128 : (2 ^ a + 1) * 128 * ∏ q ∈ Q, (q + 1) =
      2 ^ (a + 1) * 125 * ∏ q ∈ Q, q := by
    rw [pow_succ]
    nlinarith only [EQ]
  have C : Erdos1052Wall3Certificate.Ctx Q a :=
    { hP := hQ, E := E128, s1 := s1, s3 := s3, s6 := s6, led := led, hm := hm }
  exact Erdos1052Wall3Certificate.forest_contradiction C (residual_excluded h5)

end Erdos1052W3Cancellation

/-!
High-valuation exclusion copied from @MatriX-, PR #39114,
head b890193c0b442370b6c90b2b0ca11f966f770a9a.
https://github.com/lefttosolve2/open-math-agents/pull/39114
Only the namespace is renamed and the original OMA target footer is omitted.
The unconditional helper rules out every positive binary exponent divisible by 8192
when 5^4 is the only repeated odd prime power. It uses the merged path and
source-uniqueness lemmas credited in the original source.
-/

/-! For sole repeated odd core 5^4, no positive a divisible by 8192 is possible.
New rational path weights and 5-adic leaf budget; builds on the existing Graham
path-bound lemmas and forced closure from the merged ancestor reductions. -/
namespace Erdos1052HighFiveCopied
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

-- Exact beta weights for the 5^4 core; uses ancestor B_step, step_ge, one_add_le_B, two_mul_le.
def beta (q : ℕ) : ℚ :=
  if q = 3 then 1667 / 1250 else
  if q = 7 then 640128 / 514375 else
  if q = 13 then 560112 / 514375 else
  if q = 103 then 520104 / 514375 else
  if q = 823 then 515103 / 514375 else
  if q = 31 then 224 / 213 else
  if q = 61 then 217 / 213 else
  if q = 487 then 4880 / 4869 else
  if q = 127 then 1280 / 1269 else
  if q = 1777 then 4445889 / 4442500 else
  if q = 19 then 800 / 729 else
  if q = 37 then 760 / 729 else
  if q = 73 then 740 / 729 else
  if q = 1021 then 4088 / 4083 else
  if q = 199 then 1400 / 1389 else
  if q = 397 then 1393 / 1389 else
  if q = 79 then 320 / 313 else
  if q = 157 then 316 / 313 else
  if q = 313 then 314 / 313 else
  ((q : ℚ) + 1) / ((q : ℚ) - 1)

private theorem beta_default {p : ℕ}
    (h : ¬ (p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313)) :
    beta p = ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  push_neg at h
  rcases h with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313⟩
  simp only [beta, h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, h79, h157, h313, if_false]

set_option maxHeartbeats 2000000 in
theorem beta_bounds {p : ℕ} (hp : 2 ≤ p) :
    1 + 1 / (p : ℚ) ≤ beta p ∧ beta p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
  by_cases h : p = 3 ∨ p = 7 ∨ p = 13 ∨ p = 103 ∨ p = 823 ∨ p = 31 ∨ p = 61 ∨ p = 487 ∨ p = 127 ∨ p = 1777 ∨ p = 19 ∨ p = 37 ∨ p = 73 ∨ p = 1021 ∨ p = 199 ∨ p = 397 ∨ p = 79 ∨ p = 157 ∨ p = 313
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [beta]
  · rw [beta_default h]
    exact ⟨one_add_le_B hp, le_rfl⟩

theorem beta_pos {p : ℕ} (hp : 2 ≤ p) : 0 < beta p :=
  lt_of_lt_of_le (by positivity : (0 : ℚ) < 1 + 1 / (p : ℚ)) (beta_bounds hp).1

set_option maxHeartbeats 4000000 in
theorem beta_edge {p c : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hmod : p ≤ 10000 → p % 3 ≠ 2) (hc : c.Prime) (hc2 : c ≠ 2)
    (hd : c ∣ p + 1) (hc79 : c ≠ 79) (hc157 : c ≠ 157) (hc313 : c ≠ 313) :
    (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
  have hB := (beta_bounds hp.two_le).2
  have h2 : 2 ∣ p + 1 := by
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · omega
  have hcop : Nat.Coprime 2 c := (Nat.coprime_primes Nat.prime_two hc).mpr (Ne.symm hc2)
  obtain ⟨k, hk⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h2 hd
  by_cases hs : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 103 ∨ c = 823 ∨ c = 31 ∨ c = 61 ∨ c = 487 ∨ c = 127 ∨ c = 1777 ∨ c = 19 ∨ c = 37 ∨ c = 73 ∨ c = 1021 ∨ c = 199 ∨ c = 397
  · rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 3) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · exfalso
        exact hmod (by omega) (by omega)
    · by_cases hbig : 24 ≤ p
      · exact step_ge (c := 7) (t := 24) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 14 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 181 ≤ p
      · exact step_ge (c := 13) (t := 181) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 26 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 1415 ≤ p
      · exact step_ge (c := 103) (t := 1415) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 206 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 823) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 1646 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 108 ≤ p
      · exact step_ge (c := 31) (t := 108) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 62 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 853 ≤ p
      · exact step_ge (c := 61) (t := 853) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 122 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 9739 ≤ p
      · exact step_ge (c := 487) (t := 9739) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 974 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 2539 ≤ p
      · exact step_ge (c := 127) (t := 2539) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 254 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 10001 ≤ p
      · exact step_ge (c := 1777) (t := 10001) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 2 := by omega
        have hpeq : p = 3554 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 49 ≤ p
      · exact step_ge (c := 19) (t := 49) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 38 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 134 ≤ p
      · exact step_ge (c := 37) (t := 134) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 74 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 1459 ≤ p
      · exact step_ge (c := 73) (t := 1459) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 9 := by omega
        have hpeq : p = 146 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 8167 ≤ p
      · exact step_ge (c := 1021) (t := 8167) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 3 := by omega
        have hpeq : p = 2042 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 696 ≤ p
      · exact step_ge (c := 199) (t := 696) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 1 := by omega
        have hpeq : p = 398 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
    · by_cases hbig : 5557 ≤ p
      · exact step_ge (c := 397) (t := 5557) (by norm_num) hbig hB (by norm_num [beta])
      · have hkl : 1 ≤ k := by omega
        have hku : k ≤ 6 := by omega
        have hpeq : p = 794 * k - 1 := by omega
        interval_cases k <;> norm_num at hpeq <;> subst p
        all_goals first
          | (norm_num [beta]; done)
          | (norm_num at hp; done)
          | (norm_num at hp5; done)
          | (have hbad := hmod (by norm_num); norm_num at hbad)
  · have he : beta c = ((c : ℚ) + 1) / ((c : ℚ) - 1) := by
      apply beta_default
      push_neg at hs ⊢
      rcases hs with ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397⟩
      exact ⟨h3, h7, h13, h103, h823, h31, h61, h487, h127, h1777, h19, h37, h73, h1021, h199, h397, hc79, hc157, hc313⟩
    rw [he]
    exact (mul_le_mul_of_nonneg_left hB (by positivity)).trans (B_step hc.two_le (two_mul_le hc hc2 hp hp2 hd))

-- Paste inside namespace Erdos1052HighFiveCopied, after beta, beta_bounds, beta_pos.
-- Assumes the same opens as the core proof.
private theorem beta_ge_one625 {q : ℕ} (hq : q.Prime) : (1 : ℚ) ≤ beta q := by
  have h : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  linarith [(beta_bounds hq.two_le).1]

private theorem v5_sum_budget625 {m : ℕ} {P T : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hT : T ⊆ P) : ∑ q ∈ T, (q + 1).factorization 5 ≤ 4 := by
  have hb := budget5 hP hP5 E hT
  have hn : (∏ p ∈ T, (p + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p _ => by omega)
  rw [Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) hn,
    Nat.factorization_prod (fun p _ => by omega), Finsupp.finsetSum_apply] at hb
  omega

private theorem beta_smooth625 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hl : ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ¬ ∃ k : ℕ, q + 1 = 2 ^ k) (h19 : q ≠ 19) (h79 : q ≠ 79) :
    beta q ≤ (251/250 : ℚ) ^ (q+1).factorization 5 := by
  obtain ⟨k,j,hk,hj,he⟩ := zleaf_form (z := 5) (by norm_num) (by norm_num) hq hq2 hl hnm
  have hd : 5 ∣ q + 1 := by
    rw [he]
    exact (pow_dvd_pow 5 hj).mul_left _
  have hv : 1 ≤ (q+1).factorization 5 :=
    (by norm_num : Nat.Prime 5).factorization_pos_of_dvd (by omega) hd
  rcases zleaf_cases hq (fun c hc hc2 hcd => Finset.mem_singleton.mp (hl c hc hc2 hcd)) hd
    with h | h | h | h | h
  · exact (h19 h).elim
  · exact (h79 h).elim
  · subst q
    have hv2 : 2 ≤ (199+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 199 ≤ (251/250 : ℚ)^2 := by norm_num [beta]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · subst q
    have hv2 : 2 ≤ (499+1 : ℕ).factorization 5 :=
      (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5) (by norm_num)).mp (by decide)
    calc beta 499 ≤ (251/250 : ℚ)^2 := by norm_num [beta]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv2
  · have hB : beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := (beta_bounds hq.two_le).2
    calc beta q ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := hB
      _ ≤ ((1249 : ℚ) + 1) / ((1249 : ℚ) - 1) := B_anti (by norm_num) h
      _ ≤ (251/250 : ℚ)^1 := by norm_num
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) hv

private theorem prod_beta_pow625 (T : Finset ℕ)
    (h : ∀ q ∈ T, 0 ≤ beta q ∧ beta q ≤ (251/250 : ℚ)^(q+1).factorization 5) :
    ∏ q ∈ T, beta q ≤ (251/250 : ℚ)^(∑ q ∈ T, (q+1).factorization 5) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq, Finset.sum_insert hq, pow_add]
    exact mul_le_mul (h q (Finset.mem_insert_self _ _)).2
      (ih (fun p hp => h p (Finset.mem_insert_of_mem hp)))
      (Finset.prod_nonneg fun p hp => (h p (Finset.mem_insert_of_mem hp)).1)
      (by positivity)

private theorem nonmersenne_budget625 {m : ℕ} {P L : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hP5 : 5 ∉ P)
    (E : (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (hLP : L ⊆ P) (h79 : 79 ∈ P)
    (hl : ∀ q ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ ({5} : Finset ℕ))
    (hnm : ∀ q ∈ L, ¬ ∃ k : ℕ, q + 1 = 2 ^ k) :
    ∏ q ∈ L, beta q ≤ beta 79 * beta 19 * (251/250 : ℚ)^2 := by
  classical
  let U := L.erase 79
  have hUL : U ⊆ L := Finset.erase_subset _ _
  have hU79 : 79 ∉ U := Finset.notMem_erase _ _
  have hTP : insert 79 U ⊆ P := Finset.insert_subset_iff.mpr ⟨h79, hUL.trans hLP⟩
  have hLT : L ⊆ insert 79 U := by
    intro q hq
    by_cases he : q = 79
    · subst q; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨he, hq⟩)
  have hpadded : ∏ q ∈ L, beta q ≤ ∏ q ∈ insert 79 U, beta q :=
    Finset.prod_le_prod_of_subset_of_one_le hLT
      (fun q hq => (beta_pos (hP q (hLP hq)).1.two_le).le)
      (fun q hq _ => beta_ge_one625 (hP q (hTP hq)).1)
  have hb := v5_sum_budget625 hP hP5 E hTP
  have h80 : (79+1 : ℕ).factorization 5 = 1 := by
    have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
      (by norm_num : (79+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 79+1)
    have h2 : ¬ 2 ≤ (79+1 : ℕ).factorization 5 := by
      intro h
      have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (79+1 : ℕ) ≠ 0)).mpr h
      norm_num at hd
    omega
  rw [Finset.sum_insert hU79, h80] at hb
  have hUbudget : ∑ q ∈ U, (q+1).factorization 5 ≤ 3 := by omega
  have hp79 : (0 : ℚ) ≤ beta 79 := (beta_pos (by norm_num : 2 ≤ 79)).le
  have hp19 : (0 : ℚ) ≤ beta 19 := (beta_pos (by norm_num : 2 ≤ 19)).le
  have halpha19 : (251/250 : ℚ) ≤ beta 19 := by norm_num [beta]
  have hpoint : ∀ q ∈ U, q ≠ 19 →
      0 ≤ beta q ∧ beta q ≤ (251/250 : ℚ)^(q+1).factorization 5 := by
    intro q hq hq19
    have hqL := hUL hq
    have hqP := hP q (hLP hqL)
    exact ⟨(beta_pos hqP.1.two_le).le, beta_smooth625 hqP.1 hqP.2
      (hl q hqL) (hnm q hqL) hq19 (Finset.mem_erase.mp hq).1⟩
  apply hpadded.trans
  rw [Finset.prod_insert hU79, mul_assoc (beta 79) (beta 19)]
  apply mul_le_mul_of_nonneg_left _ hp79
  by_cases h19 : 19 ∈ U
  · let V := U.erase 19
    have hV19 : 19 ∉ V := Finset.notMem_erase _ _
    have hUV : insert 19 V = U := Finset.insert_erase h19
    have h20 : (19+1 : ℕ).factorization 5 = 1 := by
      have h1 := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
        (by norm_num : (19+1 : ℕ) ≠ 0)).mp (by decide : 5^1 ∣ 19+1)
      have h2 : ¬ 2 ≤ (19+1 : ℕ).factorization 5 := by
        intro h
        have hd := (Nat.Prime.pow_dvd_iff_le_factorization (by norm_num : Nat.Prime 5)
          (by norm_num : (19+1 : ℕ) ≠ 0)).mpr h
        norm_num at hd
      omega
    rw [← hUV, Finset.sum_insert hV19, h20] at hUbudget
    have hVbudget : ∑ q ∈ V, (q+1).factorization 5 ≤ 2 := by omega
    rw [← hUV, Finset.prod_insert hV19]
    apply mul_le_mul_of_nonneg_left _ hp19
    exact (prod_beta_pow625 V (fun q hq =>
      hpoint q (Finset.mem_of_mem_erase hq) (Finset.mem_erase.mp hq).1)).trans
      (pow_le_pow_right₀ (by norm_num) hVbudget)
  · calc
      ∏ q ∈ U, beta q ≤ (251/250 : ℚ)^(∑ q ∈ U, (q+1).factorization 5) :=
        prod_beta_pow625 U (fun q hq => hpoint q hq (fun he => h19 (he ▸ hq)))
      _ ≤ (251/250 : ℚ)^3 := pow_le_pow_right₀ (by norm_num) hUbudget
      _ = (251/250 : ℚ) * (251/250)^2 := by ring
      _ ≤ beta 19 * (251/250)^2 := mul_le_mul_of_nonneg_right halpha19 (by positivity)

-- Assembly body for the 5^4 high-valuation exclusion. The edge and budget
-- helpers are being developed separately; this is not a checked proof yet.

private theorem top_large {r a : ℕ} (hr : r.Prime) (hr2 : r ≠ 2)
    (ha : 8192 ∣ a) (hd : r ∣ 2 ^ a + 1) : 10000 < r := by
  have hgt : 2 < r := by have := hr.two_le; omega
  letI : Fact r.Prime := ⟨hr⟩
  obtain ⟨m, rfl⟩ := ha
  have hzero : ((2 ^ (8192 * m) + 1 : ℕ) : ZMod r) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hzero
  have he : (2 : ZMod r) ^ (8192 * m) = -1 := eq_neg_of_add_eq_zero_left hzero
  have hne : (-1 : ZMod r) ≠ 1 := by
    intro h
    have h2 : (2 : ZMod r) = 0 := by linear_combination -h
    have h2d : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h2)
    have := Nat.le_of_dvd (by norm_num : 0 < 2) h2d
    omega
  have hx : ((2 : ZMod r) ^ m) ^ 8192 = -1 := by rw [← pow_mul, mul_comm]; exact he
  have hord : orderOf ((2 : ZMod r) ^ m) = 2 ^ (13 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 13)
      (by rw [show (2 : ℕ) ^ 13 = 8192 by norm_num, hx]; exact hne)
      (by rw [show (2 : ℕ) ^ (13 + 1) = 8192 * 2 by norm_num, pow_mul, hx]; norm_num)
  have hx0 : (2 : ZMod r) ^ m ≠ 0 := fun h0 => by
    rw [h0, zero_pow (by norm_num)] at hx
    exact one_ne_zero (neg_eq_zero.mp hx.symm)
  obtain ⟨k, hk⟩ := hord ▸ ZMod.orderOf_dvd_card_sub_one hx0
  norm_num at hk
  omega

set_option maxHeartbeats 4000000 in
private theorem kill_high {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h5 : 5 ∉ P)
    (E : (2 ^ a + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 5 ^ 4 * ∏ p ∈ P, p)
    (ha : 8192 ∣ a) (ha0 : 0 < a) : False := by
  classical
  obtain ⟨S1, S2, S3, _, _, _, S7, S8⟩ := facts hP hK54 E
  have h313 := S7 313 (by norm_num) (by norm_num) (by decide) (by norm_num)
  have h157 := S1 157 (by norm_num) (by norm_num) (by decide) 313 h313 (by norm_num)
  have h79 := S1 79 (by norm_num) (by norm_num) (by decide) 157 h157 (by norm_num)
  have ham : a % 2 = 0 := by obtain ⟨k, hk⟩ := ha; omega
  have hmod : (2 ^ a + 1) % 3 = 2 := by
    obtain ⟨k, hk⟩ : ∃ k, a = 2*k := ⟨a/2, by omega⟩
    rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  obtain ⟨r, hr, hrd, hrmod⟩ := exists_prime_mod3 _ hmod
  have hr2 : r ≠ 2 := by
    intro he
    subst r
    have hd := (Nat.dvd_add_right (dvd_pow_self 2 ha0.ne')).mp hrd
    norm_num at hd
  have hrlarge := top_large hr hr2 ha hrd
  have hrP := S2 r hr hr2 (by simp; omega) hrd
  have hr3 : 3 ∣ r + 1 := by omega
  have hsmall : ∀ p ∈ P, p ≤ 10000 → p % 3 ≠ 2 := by
    intro p hp hle hmodp
    have hp3 : 3 ∣ p + 1 := by omega
    have he := S3 3 (by norm_num) (by norm_num) (by decide) p hp r hrP hp3 hr3
    omega
  have hstep : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ c' : ℕ, c'.Prime → c' ≠ 2 → c' ∉ ({5} : Finset ℕ) → c' ∣ p + 1 → c ≤ c') →
      beta c ≠ ((c : ℚ) + 1) / ((c : ℚ) - 1) → (1 + 1 / (c : ℚ)) * beta p ≤ beta c := by
    intro p hp c hc hd _ _
    by_cases hc79 : c = 79
    · subst c
      have he := S3 79 (by norm_num) (by norm_num) (by decide) p hp 157 h157 hd (by norm_num)
      subst p
      norm_num [beta]
    by_cases hc157 : c = 157
    · subst c
      have he := S3 157 (by norm_num) (by norm_num) (by decide) p hp 313 h313 hd (by norm_num)
      subst p
      norm_num [beta]
    by_cases hc313 : c = 313
    · subst c
      exact (S8 313 (by norm_num) (by norm_num) (by decide) (by norm_num) p hp hd).elim
    exact beta_edge (hP p hp).1 (hP p hp).2 (fun e => h5 (e ▸ hp))
      (hsmall p hp) (hP c hc).1 (hP c hc).2 hd hc79 hc157 hc313
  obtain ⟨L, hLP, hL, hmain⟩ := master_gen hP hK54 (by norm_num) E beta
    (fun p hp => beta_bounds (hP p hp).1.two_le) hstep
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hm := mersenne_bound beta M (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
    (fun q hq => (Finset.mem_filter.mp hq).2)
    (fun q hq => ⟨beta_pos (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le,
      (beta_bounds (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).2⟩) (by norm_num [beta])
  have hZP : Z ⊆ P := (Finset.filter_subset _ _).trans hLP
  have hz := nonmersenne_budget625 hP h5 E hZP h79
    (fun q hq => hL q (Finset.mem_filter.mp hq).1) (fun q hq => (Finset.mem_filter.mp hq).2)
  have hprod : ∏ q ∈ L, beta q ≤
      ((beta 3 * beta 7 * beta 31 * beta 127) * (2048 / 2047)) *
      (beta 79 * beta 19 * (251/250)^2) := by
    rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) beta]
    exact mul_le_mul hm hz (Finset.prod_nonneg fun q hq =>
      (beta_pos (hP q (hLP (Finset.mem_filter.mp hq).1)).1.two_le).le) (by norm_num [beta])
  have ha13 : 13 ≤ a := by obtain ⟨k, hk⟩ := ha; omega
  have hmain' : (2 : ℚ) ≤ (1 + 1 / (2 : ℚ)^a) * (626/625) * ∏ q ∈ L, beta q := by
    norm_num at hmain ⊢
    exact hmain
  apply fin5 ha13 (hmain'.trans (mul_le_mul_of_nonneg_left hprod (by positivity)))
  norm_num [beta]

-- The three site targets differ only in the supplied congruence on a.
private theorem high_core_impossible {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4) (ha : 8192 ∣ padicValNat 2 n) : False := by
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hS
  have hzpf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h5 : 5 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ)) := by simp
  have ha0 : 0 < padicValNat 2 n := by
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd h.2.ne' (two_dvd_of_isUnitaryPerfect h)
  exact kill_high hP h5 E ha ha0

end Erdos1052HighFiveCopied

/-!
The elementary dyadic lift below is adapted from @adammcarter's merged PR #10280.
Together with the credited high-valuation proof and new W3 certificate, it closes
all of the sole repeated 5^4 target, without relying on either pending reduction.
-/
namespace Erdos1052FiveFourAssembly

private theorem lift_exp {m r : ℕ} (h : m % 2 ^ r = 0)
    (hn : m % 2 ^ (r + 1) ≠ 2 ^ r) : m % 2 ^ (r + 1) = 0 := by
  obtain ⟨t, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  rw [pow_succ] at hn ⊢
  rcases Nat.even_or_odd' t with ⟨s, rfl | rfl⟩
  · rw [show 2 ^ r * (2 * s) = 2 ^ r * 2 * s by ring]
    exact Nat.mul_mod_right _ _
  · exfalso
    apply hn
    rw [show 2 ^ r * (2 * s + 1) = 2 ^ r + 2 ^ r * 2 * s by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by
        have : 0 < 2 ^ r := by positivity
        omega)]

end Erdos1052FiveFourAssembly

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n h hS he hev ha hR
  exfalso
  by_cases h4 : padicValNat 2 n % 4 = 2
  · obtain ⟨hP, h5P, E⟩ :=
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1.setup h hS
    rw [he] at E
    norm_num only [show (5 : ℕ) ^ 4 = 625 by norm_num,
      show (1 : ℕ) + 625 = 626 by norm_num] at E
    exact Erdos1052W3Cancellation.excluded_branch h4 ha hP h5P E
  · have c2 : padicValNat 2 n % 2 ^ 2 = 0 := by
      have := Nat.even_iff.mp hev
      norm_num
      omega
    have c3 := Erdos1052FiveFourAssembly.lift_exp c2 (hR 2 (by simp))
    have c4 := Erdos1052FiveFourAssembly.lift_exp c3 (hR 3 (by simp))
    have c5 := Erdos1052FiveFourAssembly.lift_exp c4 (hR 4 (by simp))
    have c6 := Erdos1052FiveFourAssembly.lift_exp c5 (hR 5 (by simp))
    have c7 := Erdos1052FiveFourAssembly.lift_exp c6 (hR 6 (by simp))
    have c8 := Erdos1052FiveFourAssembly.lift_exp c7 (hR 7 (by simp))
    have c9 := Erdos1052FiveFourAssembly.lift_exp c8 (hR 8 (by simp))
    have c10 := Erdos1052FiveFourAssembly.lift_exp c9 (hR 9 (by simp))
    have c11 := Erdos1052FiveFourAssembly.lift_exp c10 (hR 10 (by simp))
    have c12 := Erdos1052FiveFourAssembly.lift_exp c11 (hR 11 (by simp))
    have c13 := Erdos1052FiveFourAssembly.lift_exp c12 (hR 12 (by simp))
    have hd : 8192 ∣ padicValNat 2 n := by
      norm_num at c13
      exact Nat.dvd_of_mod_eq_zero c13
    exact Erdos1052HighFiveCopied.high_core_impossible h hS he hd
