/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.GenD.Signed.RouteI.ColCert.All
import Submission.Astra.ColHard
import Submission.Astra.ColUnit000
import Submission.Astra.ColUnit001
import Submission.Astra.ColUnit002
import Submission.Astra.ColUnit010
import Submission.Astra.ColUnit011
import Submission.Astra.ColUnit012
import Submission.Astra.ColUnit020
import Submission.Astra.ColUnit021
import Submission.Astra.ColUnit022
import Submission.Astra.ColUnit030
import Submission.Astra.ColUnit031
import Submission.Astra.ColUnit032
import Submission.Astra.ColUnit040
import Submission.Astra.ColUnit041
import Submission.Astra.ColUnit042
import Submission.Astra.ColUnit050
import Submission.Astra.ColUnit051
import Submission.Astra.ColUnit052
import Submission.Astra.ColUnit060
import Submission.Astra.ColUnit061
import Submission.Astra.ColUnit062
import Submission.Astra.ColUnit070
import Submission.Astra.ColUnit071
import Submission.Astra.ColUnit072
import Submission.Astra.ColUnit080
import Submission.Astra.ColUnit081
import Submission.Astra.ColUnit082
import Submission.Astra.ColUnit090
import Submission.Astra.ColUnit091
import Submission.Astra.ColUnit092
import Submission.Astra.ColUnit100
import Submission.Astra.ColUnit101
import Submission.Astra.ColUnit102
import Submission.Astra.ColUnit110
import Submission.Astra.ColUnit111
import Submission.Astra.ColUnit112
import Submission.Astra.ColUnit120
import Submission.Astra.ColUnit121
import Submission.Astra.ColUnit122

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

def checked (u : UnitD) : Prop :=
  finMv u move0 move1 cut0 cut1 cut2 = true ∨ ∃ L, pass u L = true

theorem block0 : ∀ u ∈ L0, checked u :=
  List.forall_mem_cons.2 ⟨Or.inl pass1,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass2⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass3,
  List.forall_mem_cons.2 ⟨Or.inl pass4,
  List.forall_mem_cons.2 ⟨Or.inr ⟨32, pass5⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass6⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass7,
  List.forall_mem_cons.2 ⟨Or.inl pass8,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass9⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass10,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass11⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass12⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass13,
  List.forall_mem_cons.2 ⟨Or.inl pass14,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass15⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass16,
  List.forall_mem_cons.2 ⟨Or.inl pass17,
  List.forall_mem_cons.2 ⟨Or.inl pass18,
  List.forall_mem_cons.2 ⟨Or.inl pass19,
  List.forall_mem_cons.2 ⟨Or.inl pass20,
  List.forall_mem_cons.2 ⟨Or.inl pass21,
  List.forall_mem_cons.2 ⟨Or.inl pass22,
  List.forall_mem_cons.2 ⟨Or.inl pass23,
  List.forall_mem_cons.2 ⟨Or.inl pass24,
  List.forall_mem_cons.2 ⟨Or.inl pass25,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass26⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass27,
  List.forall_mem_cons.2 ⟨Or.inl pass28,
  List.forall_mem_cons.2 ⟨Or.inl pass29,
  List.forall_mem_cons.2 ⟨Or.inl pass30,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block1 : ∀ u ∈ L1, checked u :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass31⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass32⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass33⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass34⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass35,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass36⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass37,
  List.forall_mem_cons.2 ⟨Or.inl pass38,
  List.forall_mem_cons.2 ⟨Or.inl pass39,
  List.forall_mem_cons.2 ⟨Or.inl pass40,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass41⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass42,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass43⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass44⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass45⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass46⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass47,
  List.forall_mem_cons.2 ⟨Or.inl pass48,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass49⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass50,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass51⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass52,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass53⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass54,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass55⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass56,
  List.forall_mem_cons.2 ⟨Or.inl pass57,
  List.forall_mem_cons.2 ⟨Or.inl pass58,
  List.forall_mem_cons.2 ⟨Or.inl pass59,
  List.forall_mem_cons.2 ⟨Or.inl pass60,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block2 : ∀ u ∈ L2, checked u :=
  List.forall_mem_cons.2 ⟨Or.inl pass61,
  List.forall_mem_cons.2 ⟨Or.inl pass62,
  List.forall_mem_cons.2 ⟨Or.inl pass63,
  List.forall_mem_cons.2 ⟨Or.inl pass64,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass65⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass66⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass67⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass68⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass69,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass70⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass71⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass72⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass73⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass74⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass75,
  List.forall_mem_cons.2 ⟨Or.inl pass76,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass77⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass78,
  List.forall_mem_cons.2 ⟨Or.inl pass79,
  List.forall_mem_cons.2 ⟨Or.inl pass80,
  List.forall_mem_cons.2 ⟨Or.inl pass81,
  List.forall_mem_cons.2 ⟨Or.inl pass82,
  List.forall_mem_cons.2 ⟨Or.inl pass83,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass84⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass85⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass86,
  List.forall_mem_cons.2 ⟨Or.inl pass87,
  List.forall_mem_cons.2 ⟨Or.inl pass88,
  List.forall_mem_cons.2 ⟨Or.inl pass89,
  List.forall_mem_cons.2 ⟨Or.inl pass90,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block3 : ∀ u ∈ L3, checked u :=
  List.forall_mem_cons.2 ⟨Or.inl pass91,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass92⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass93⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass94,
  List.forall_mem_cons.2 ⟨Or.inl pass95,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass96⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass97⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass98⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass99⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass100⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass101⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass102⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass103⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨28, pass104⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨32, pass105⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass106⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass107⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨24, pass108⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨32, pass109⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass110⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass111⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass112⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass113⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass114⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass115⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass116⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass117⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass118⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass119⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass120⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block4 : ∀ u ∈ L4, checked u :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass121⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass122⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass123⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass124⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass125⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass126⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass127⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass128⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass129⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass130⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass131⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass132⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass133⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass134⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass135⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass136⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass137⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass138⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass139⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass140⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass141⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass142⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass143⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass144⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass145⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass146⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass147⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass148⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass149⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass150⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block5 : ∀ u ∈ L5, checked u :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass151⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass152⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass153⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass154⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass155⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass156⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass157⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass158⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass159⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass160⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass161⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass162⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass163⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨28, pass164⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass165⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass166⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass167⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass168⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass169⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass170⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass171⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass172⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨24, pass173⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨24, pass174⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨24, pass175⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass176⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass177⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass178⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass179⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨32, pass180⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block6 : ∀ u ∈ L6, checked u :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass181⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass182⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass183⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass184⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass185⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass186⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass187⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨28, pass188⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass189⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass190⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass191⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass192⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass193⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass194⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass195⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass196,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass197⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass198⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass199,
  List.forall_mem_cons.2 ⟨Or.inl pass200,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass201⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass202⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass203⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass204⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass205⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass206⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass207⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass208⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨32, pass209⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass210⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block7 : ∀ u ∈ L7, checked u :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass211⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass212⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass213,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass214⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass215,
  List.forall_mem_cons.2 ⟨Or.inl pass216,
  List.forall_mem_cons.2 ⟨Or.inl pass217,
  List.forall_mem_cons.2 ⟨Or.inl pass218,
  List.forall_mem_cons.2 ⟨Or.inl pass219,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass220⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass221⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass222,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass223⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass224⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass225⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass226⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass227⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass228⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass229,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass230⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass231⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass232⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass233⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass234⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass235⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass236⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass237⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass238⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass239⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass240⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block8 : ∀ u ∈ L8, checked u :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass241⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass242⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass243⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass244⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass245,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass246⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass247⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass248⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass249⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass250⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass251,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass252⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass253⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass254⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass255⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass256⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass257,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass258⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨28, pass259⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass260⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass261⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass262⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass263,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass264⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass265⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass266⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass267,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass268⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass269⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass270⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block9 : ∀ u ∈ L9, checked u :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass271⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass272⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass273⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass274⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass275⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass276⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass277⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass278⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass279,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass280⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass281⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass282⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass283⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass284⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass285⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass286⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass287,
  List.forall_mem_cons.2 ⟨Or.inl pass288,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass289⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass290⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass291⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass292⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨1, pass293⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass294,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass295⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass296⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass297⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass298,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass299⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass300⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block10 : ∀ u ∈ L10, checked u :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass301⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass302,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass303⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass304⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass305⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass306,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass307⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass308⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass309⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass310⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass311⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass312⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass313⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass314⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass315⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass316⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass317⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass318⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass319⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass320⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨24, pass321⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass322⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass323⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass324⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass325⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass326,
  List.forall_mem_cons.2 ⟨Or.inl pass327,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass328⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass329⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass330⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block11 : ∀ u ∈ L11, checked u :=
  List.forall_mem_cons.2 ⟨Or.inl pass331,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass332⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨3, pass333⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass334⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass335⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass336,
  List.forall_mem_cons.2 ⟨Or.inl pass337,
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass338⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass339,
  List.forall_mem_cons.2 ⟨Or.inr ⟨32, pass340⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass341,
  List.forall_mem_cons.2 ⟨Or.inl pass342,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass343⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass344,
  List.forall_mem_cons.2 ⟨Or.inl pass345,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass346⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass347,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass348⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨28, pass349⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨24, pass350⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass351⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass352⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass353⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass354⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass355⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨20, pass356⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass357⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass358⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨12, pass359⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass360⟩,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem block12 : ∀ u ∈ L12, checked u :=
  List.forall_mem_cons.2 ⟨Or.inr ⟨6, pass361⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass362⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass363,
  List.forall_mem_cons.2 ⟨Or.inl pass364,
  List.forall_mem_cons.2 ⟨Or.inl pass365,
  List.forall_mem_cons.2 ⟨Or.inl pass366,
  List.forall_mem_cons.2 ⟨Or.inl pass367,
  List.forall_mem_cons.2 ⟨Or.inl pass368,
  List.forall_mem_cons.2 ⟨Or.inl pass369,
  List.forall_mem_cons.2 ⟨Or.inl pass370,
  List.forall_mem_cons.2 ⟨Or.inr ⟨2, pass371⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass372,
  List.forall_mem_cons.2 ⟨Or.inl pass373,
  List.forall_mem_cons.2 ⟨Or.inl pass374,
  List.forall_mem_cons.2 ⟨Or.inl pass375,
  List.forall_mem_cons.2 ⟨Or.inl pass376,
  List.forall_mem_cons.2 ⟨Or.inr ⟨16, pass377⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨8, pass378⟩,
  List.forall_mem_cons.2 ⟨Or.inr ⟨4, pass379⟩,
  List.forall_mem_cons.2 ⟨Or.inl pass380,
  List.forall_mem_cons.2 ⟨Or.inl pass381,
  List.forall_mem_cons.2 ⟨Or.inl pass382,
  List.forall_mem_cons.2 ⟨Or.inl pass383,
  List.forall_mem_cons.2 ⟨Or.inl pass384,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

theorem checked_all : ∀ u ∈ ColCert.All.Lall, checked u :=
  List.forall_mem_append.2 ⟨block0,
  List.forall_mem_append.2 ⟨block1,
  List.forall_mem_append.2 ⟨block2,
  List.forall_mem_append.2 ⟨block3,
  List.forall_mem_append.2 ⟨block4,
  List.forall_mem_append.2 ⟨block5,
  List.forall_mem_append.2 ⟨block6,
  List.forall_mem_append.2 ⟨block7,
  List.forall_mem_append.2 ⟨block8,
  List.forall_mem_append.2 ⟨block9,
  List.forall_mem_append.2 ⟨block10,
  List.forall_mem_append.2 ⟨block11,
  block12⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

#print axioms checked_all

end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
